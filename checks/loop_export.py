# /// script
# requires-python = ">=3.10"
# dependencies = ["chess==1.11.2"]
# ///
"""Search for a full-game defense and emit a Lean replay. Lean rechecks every local condition."""

import argparse
import sys

import chess
import chess.engine


def code(b):
    """The numeric key used by Replay, with a legal en passant target only."""
    digits = " KQRBNPkqrbnp"
    k = sum(digits.index(p.symbol()) << (12 + 4 * sq) for sq, p in b.piece_map().items())
    rights = sum(1 << i for i, sq in enumerate((chess.H1, chess.A1, chess.H8, chess.A8))
                 if b.castling_rights & chess.BB_SQUARES[sq])
    ep = b.ep_square + 1 if b.has_legal_en_passant() else 0
    return k + (not b.turn) + 2 * rights + 32 * ep


def tree(keys):
    if not keys:
        return ".leaf"
    i = len(keys) // 2
    return f"(.node {tree(keys[:i])}\n  {keys[i]} 0 {tree(keys[i + 1:])})"


def proof(size, pad="  "):
    if size <= 2:
        return "as_aux_lemma => decide +kernel"
    left = size // 2
    steps = (proof(left, pad + "  "), "as_aux_lemma => decide +kernel",
             proof(size - left - 1, pad + "  "))
    return "apply Tree.all_node" + "".join(f"\n{pad}· {s}" for s in steps)


def edges(root, choices, defender):
    """A single key per reached position. Stop at a previously expanded key."""
    todo = [root]
    graph = {}
    while todo:
        b = todo.pop()
        k = code(b)
        if k in graph:
            continue
        if b.is_checkmate() and b.turn == defender:
            raise ValueError(f"Lost at {b.fen()}")
        moves = list(b.legal_moves)
        if b.turn == defender and moves:
            if k not in choices or choices[k] not in moves:
                raise ValueError(f"No legal defense at {b.fen()}")
            moves = [choices[k]]
        graph[k] = set()
        for m in moves:
            q = b.copy(stack=False)
            q.push(m)
            graph[k].add(code(q))
            todo.append(q)
    return graph


def source(b, choices, defender, namespace):
    graph = edges(b, choices, defender)
    color = "white" if defender == chess.BLACK else "black"
    out = ["import SolveChess.ReplayParts", "", f"namespace {namespace}",
           "", "open SolveChess.Replay", "", "set_option maxRecDepth 36000",
           "set_option maxHeartbeats 100000000", "set_option Elab.async false", ""]
    for name, side in [("replies", defender), ("attacks", not defender)]:
        rows = {k for k in graph if (k % 2 == 0) == side}
        needs = {q for k in rows for q in graph[k]} - rows
        out += [f"-- {len(rows)} local positions and {len(needs)} requests.",
                f"def {name} : Part where", "  rows := " + tree(sorted(rows)),
                "  needs := " + tree(sorted(needs)), "",
                f"theorem {name}_ok : Part.check .{color} {name} = true := by",
                "  unfold Part.check " + name,
                "  " + proof(len(rows)), ""]
    out += ["def parts := [replies, attacks]", "",
            f"theorem checked : ∀ a ∈ parts, Part.check .{color} a = true := by",
            "  simp [parts, replies_ok, attacks_ok]", "",
            "theorem joined : Part.links parts = true := by decide +kernel", "",
            f"end {namespace}", ""]
    return "\n".join(out)


class Exhausted(Exception):
    pass


def search(root, defender, turns, quiet, budget, engine=None, engine_nodes=1000):
    """Keep one move for the defender, all opposing moves, and allow cycles.

    The trail records tentative obligations. A failed branch removes every
    entry it introduced, including children that depended on that branch.
    A successful path can reuse an ancestor even before its siblings pass.
    The final graph is replayed independently before exporting any proof.
    """
    choices, hints = {}, {}
    trail, active = [], set()
    count = 0

    def order(b, moves, k):
        if b.turn != defender:
            return moves
        if engine and len(moves) > 1 and k not in hints:
            limit = chess.engine.Limit(nodes=engine_nodes)
            hints[k] = engine.play(b, limit, root_moves=moves).move
        def priority(m):
            capture = b.is_capture(m)
            b.push(m)
            freedom = b.legal_moves.count()
            check = b.is_check()
            b.pop()
            return m != hints.get(k), freedom, not check, not capture, m.uci()

        return sorted(moves, key=priority)

    def visit(b, n, left):
        nonlocal count
        k = code(b)
        if k in active:
            return True
        if count >= budget:
            raise Exhausted
        count += 1
        moves = list(b.legal_moves)
        own = b.turn == defender
        if not moves:
            return not (own and b.is_check())
        if own and n == 0:
            return False
        if own and not left:
            moves = [m for m in moves if b.gives_check(m)]
        checkpoint = len(trail)
        trail.append(k)
        active.add(k)
        for m in order(b, moves, k):
            b.push(m)
            ok = visit(b, n - own, left - (own and not b.is_check()))
            b.pop()
            if own and ok:
                choices[k] = m
                return True
            if not own and not ok:
                break
        else:
            if not own:
                return True
        while len(trail) > checkpoint:
            old = trail.pop()
            active.remove(old)
            choices.pop(old, None)
        return False

    try:
        if visit(root.copy(stack=False), turns, quiet):
            return choices, count
    except Exhausted:
        pass
    return None, count


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("moves", nargs="*", help="UCI moves from the standard initial position")
    parser.add_argument("--defender", choices=("white", "black"), help="default is side to move")
    parser.add_argument("--turns", type=int, required=True, help="new defensive choices per path")
    parser.add_argument("--quiet", type=int, help="allow at most this many non-checks on a path")
    parser.add_argument("--nodes", type=int, default=100000)
    parser.add_argument("--stockfish", help="optional UCI engine for ordering defensive moves")
    parser.add_argument("--engine-nodes", type=int, default=1000)
    parser.add_argument("--namespace", default="SolveChess.Loop")
    args = parser.parse_args()
    if not all(word.isidentifier() for word in args.namespace.split(".")):
        parser.error("Invalid namespace")
    limit = args.turns if args.quiet is None else args.quiet
    if not (0 <= limit <= args.turns and args.nodes > 0 and args.engine_nodes > 0):
        parser.error("Invalid search limits")
    root = chess.Board()
    for token in args.moves:
        if root.is_game_over() or token == "0000":
            parser.error("Not a live prefix")
        root.push_uci(token)
    defender = root.turn if args.defender is None else args.defender == "white"
    if root.is_game_over():
        parser.error("The game has already ended")
    engine = None
    try:
        if args.stockfish:
            engine = chess.engine.SimpleEngine.popen_uci(args.stockfish)
            engine.configure({"Threads": 1, "Hash": 32})
        choices, count = search(root, defender, args.turns, limit, args.nodes, engine, args.engine_nodes)
    finally:
        if engine:
            engine.quit()
    if choices is None:
        sys.exit(f"Open after {count} visits. No certificate emitted.")
    print(f"{count} visits, {len(choices)} defensive choices", file=sys.stderr)
    sys.stdout.buffer.write(source(root, choices, defender, args.namespace).encode("utf-8"))


if __name__ == "__main__":
    main()
