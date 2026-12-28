"""Propose cell certificates. Lean checks every one of them.

A cell is a background of pieces, a side to move and an en passant target,
with a set of king placements stored as one integer. The set operations
here mirror `SolveChess/Cells`. A mistake makes Lean reject a proposal.

Three modes answer three questions. `pack` keeps the positions of a stored
certificate. `prune` starts from those positions, chooses White's replies
again and drops what they do not reach. `solve` sees only the start.
"""
from __future__ import annotations

import time
from collections import deque
from functools import lru_cache

import chess

from regionlib import code, decode, read_tree

W, B = chess.WHITE, chess.BLACK
FULL = (1 << 4096) - 1
ROW = (1 << 64) - 1
COL = sum(1 << 64 * i for i in range(64))
UNIT = {W: 64, B: 1}


def spread(c, squares: int) -> int:
    """All pairs whose king of color c stands on one of the squares."""
    if c == B:
        return COL * squares
    out = 0
    for s in chess.scan_forward(squares):
        out |= ROW << 64 * s
    return out


def pair(w: int, b: int) -> int:
    return 1 << 64 * w + b


NEAR = sum(pair(w, b) for w in range(64) for b in range(64) if chess.square_distance(w, b) <= 1)
EDGE = {c: [spread(c, ~m & ROW) for m in (chess.BB_FILE_H, chess.BB_FILE_A, chess.BB_RANK_8,
                                          chess.BB_RANK_1)] for c in (W, B)}


def steps(c, X):
    """The eight king steps, each as a set of arrivals."""
    e, w, n, s = EDGE[c]
    u = UNIT[c]
    right, left = (X & e) << u, (X & w) >> u
    for Y in (X, right, left):
        yield (Y & n) << 8 * u
        yield (Y & s) >> 8 * u
    yield right
    yield left


def around(c, X):
    out = 0
    for Y in steps(c, X):
        out |= Y
    return out


# A background is a python-chess board without kings, turn or flags. Its
# pieces as a sorted tuple serve as the dictionary key.

def freeze(b: chess.Board) -> tuple:
    return tuple(sorted((s, p.symbol()) for s, p in b.piece_map().items()))


@lru_cache(maxsize=None)
def thaw(S: tuple) -> chess.Board:
    b = chess.Board(None)
    for s, x in S:
        b.set_piece_at(s, chess.Piece.from_symbol(x))
    return b


def gone(S, a) -> bool:
    return all(x.isupper() != a for _, x in S)


@lru_cache(maxsize=None)
def checked(S, c) -> int:
    """Pairs with the king of color c in check. The other king can block."""
    b, out = thaw(S), NEAR
    for s in chess.scan_forward(b.occupied_co[not c]):
        slider = b.piece_type_at(s) in (chess.BISHOP, chess.ROOK, chess.QUEEN)
        for t in chess.scan_forward(b.attacks_mask(s)):
            Y = spread(c, 1 << t)
            if slider:
                Y &= ~spread(not c, chess.between(s, t))
            out |= Y
    return out


def drop(S, *squares) -> tuple:
    return tuple(x for x in S if x[0] not in squares)


@lru_cache(maxsize=None)
def moves(S, c, ep) -> list:
    """Background moves as (move, next background, jumped square, barred pairs)."""
    b = thaw(S).copy(stack=False)
    b.turn, b.ep_square = c, ep
    out = []
    for m in b.generate_pseudo_legal_moves():
        piece = b.piece_at(m.from_square)
        cap = m.to_square
        if piece.piece_type == chess.PAWN and chess.square_file(m.from_square) != \
                chess.square_file(m.to_square) and not b.piece_at(m.to_square):
            cap = chess.square(chess.square_file(m.to_square), chess.square_rank(m.from_square))
        kind = m.promotion or piece.piece_type
        after = tuple(sorted(drop(S, m.from_square, cap) +
                             ((m.to_square, chess.Piece(kind, c).symbol()),)))
        lane = 1 << m.to_square
        if piece.piece_type != chess.KNIGHT:
            lane |= chess.between(m.from_square, m.to_square)
        jump = None
        if piece.piece_type == chess.PAWN and abs(m.from_square - m.to_square) == 16:
            jump = (m.from_square + m.to_square) // 2
        out.append((m, after, jump, spread(W, lane) | spread(B, lane) | checked(after, c)))
    return out


@lru_cache(maxsize=None)
def passing(S, c, ep) -> int:
    out = 0
    for m, _, _, barred in moves(S, c, ep):
        if m.to_square == ep and thaw(S).piece_type_at(m.from_square) == chess.PAWN and \
                chess.square_file(m.from_square) != chess.square_file(ep):
            out |= FULL & ~barred
    return out


def occupied(S) -> int:
    return sum(1 << s for s, _ in S)


@lru_cache(maxsize=None)
def landing(S, c) -> int:
    """Pairs on which the king of color c may arrive without a capture."""
    return FULL & ~(spread(c, occupied(S)) | checked(S, c))


@lru_cache(maxsize=None)
def grabs(S, c) -> list:
    """King captures as (next background, arrivals)."""
    return [(drop(S, s), spread(c, 1 << s) & ~checked(drop(S, s), c))
            for s, x in S if x.isupper() != c]


class Cells:
    """Held pairs by (background, turn, target) for the attacker `a`."""

    def __init__(self, a=B):
        self.a = a
        self.X: dict[tuple, int] = {}

    def look(self, S, c, ep) -> int:
        return FULL if gone(S, self.a) else self.X.get((S, c, ep), 0)

    def arrive(self, S, c, move) -> int:
        _, after, jump, _ = move
        if jump is None:
            return self.look(after, not c, None)
        can = passing(after, not c, jump)
        if not can:
            return self.look(after, not c, None)
        return self.look(after, not c, jump) & can | self.look(after, not c, None) & ~can

    def reach(self, S, c, ep, full=False) -> int:
        look = (lambda *_: FULL) if full else self.look
        G = look(S, not c, None) & landing(S, c)
        for after, where in grabs(S, c):
            G |= look(after, not c, None) & where
        out = around(c, G)
        for m in moves(S, c, ep):
            out |= (FULL if full else self.arrive(S, c, m)) & ~m[3]
        return out

    def good(self, cell) -> int:
        """The pairs that pass the local test, given all the held pairs."""
        S, c, ep = cell
        if c != self.a:
            out = self.reach(S, c, ep)
            left = self.X[cell] & ~out
            if left:
                out |= left & ~self.reach(S, c, ep, full=True) & ~checked(S, c)
            return out
        bad = landing(S, c) & ~self.look(S, not c, None)
        for after, where in grabs(S, c):
            bad |= where & ~self.look(after, not c, None)
        bad = around(c, bad)
        for m in moves(S, c, ep):
            bad |= ~m[3] & ~self.arrive(S, c, m)
        return FULL & ~bad

    def neighbors(self, cell):
        S, c, ep = cell
        yield S, not c, None
        for after, _ in grabs(S, c):
            yield after, not c, None
        for _, after, jump, _ in moves(S, c, ep):
            yield after, not c, None
            if jump is not None and passing(after, not c, jump):
                yield after, not c, jump

    def index_users(self) -> dict[tuple, set]:
        """The cells whose test looks at a given cell."""
        users: dict[tuple, set] = {}
        for cell in self.X:
            for n in self.neighbors(cell):
                if n in self.X:
                    users.setdefault(n, set()).add(cell)
        return users

    def shrink(self, users=None, first=None, need=None, undo=None) -> int:
        """Remove unsupported pairs until every cell passes. What remains is
        the greatest closed set within the starting pool. With `need`, give
        up once that pair is gone and return -1."""
        whole = users is None
        users = self.index_users() if whole else users
        queue, rounds = deque(self.X if first is None else first), 0
        waiting = set(queue)
        while queue:
            cell = queue.popleft()
            waiting.discard(cell)
            rounds += 1
            new = self.X[cell] & self.good(cell)
            if new != self.X[cell]:
                if undo is not None:
                    undo.setdefault(cell, self.X[cell])
                self.X[cell] = new
                if need is not None and not self.X[need[0]] & need[1]:
                    return -1
                for u in users.get(cell, ()):
                    if u not in waiting:
                        waiting.add(u)
                        queue.append(u)
        if whole:
            self.X = {k: v for k, v in self.X.items() if v}
        return rounds

    def trim(self, start, K: int, seconds: float) -> int:
        """Drop whole backgrounds while the start stays held. This looks for
        a defense that steers play into fewer situations."""
        end, users, dropped = time.perf_counter() + seconds, self.index_users(), 0
        groups: dict[tuple, list] = {}
        for cell in self.X:
            groups.setdefault(cell[0], []).append(cell)
        # Cells with most men lie nearest the start and cut off most play.
        for S in sorted(groups, key=lambda S: (-len(S), S)):
            if time.perf_counter() > end:
                break
            if S == start[0] or not any(self.X[c] for c in groups[S]):
                continue
            undo = {c: self.X[c] for c in groups[S]}
            first = set()
            for c in groups[S]:
                self.X[c] = 0
                first |= users.get(c, set())
            if self.shrink(users, first, (start, K), undo) < 0:
                self.X.update(undo)
            else:
                dropped += 1
        self.X = {k: v for k, v in self.X.items() if v}
        return dropped

    def closed(self) -> list:
        return [cell for cell, X in self.X.items() if X & ~self.good(cell)]

    def extract(self, start, K: int) -> "Cells":
        return self.extract_all([(start, K)])

    def extract_all(self, starts) -> "Cells":
        """Keep the pairs reached from the start under one choice of replies.
        Prefer replies that stay among the cells already in use."""
        out = Cells(self.a)
        queue, waiting = deque(), set()

        def add(cell, X):
            if not X or gone(cell[0], self.a):
                return
            assert not X & ~self.X.get(cell, 0), "left the held set"
            if X & ~out.X.get(cell, 0):
                out.X[cell] = out.X.get(cell, 0) | X
                if cell not in waiting:
                    waiting.add(cell)
                    queue.append(cell)

        def send(S, c, move, X):
            _, after, jump, _ = move
            can = passing(after, not c, jump) if jump is not None else 0
            add((after, not c, jump), X & can)
            add((after, not c, None), X & ~can)

        for start, K in starts:
            add(start, K)
        while queue:
            cell = queue.popleft()
            waiting.discard(cell)
            S, c, ep = cell
            X = out.X[cell]
            if c == self.a:
                N = around(c, X)
                add((S, not c, None), N & landing(S, c))
                for after, where in grabs(S, c):
                    add((after, not c, None), N & where)
                for m in moves(S, c, ep):
                    send(S, c, m, X & ~m[3])
                continue
            # Pairs already answered inside the chosen cells need nothing.
            left = X & ~out.reach(S, c, ep)
            quiet = self.look(S, not c, None) & landing(S, c)
            for after, where in [(S, quiet)] + [
                    (n, w & self.look(n, not c, None)) for n, w in grabs(S, c)]:
                for d in range(8):
                    if not left:
                        break
                    Y = list(steps(c, left))[d] & where
                    if Y:
                        add((after, not c, None), Y)
                        left &= ~around(c, Y)
            for m in moves(S, c, ep):
                Y = left & ~m[3] & self.arrive(S, c, m)
                if Y:
                    send(S, c, m, Y)
                    left &= ~Y
            # Whatever is left is stalemate.
        return out

    def rows(self) -> list[tuple[int, int]]:
        out = []
        for (S, c, ep), X in self.X.items():
            k = int(c == B) + (32 * (1 + ep) if ep is not None else 0)
            for s, x in S:
                k += ".KQRBNPkqrbnp".index(x) << 12 + 4 * s
            out.append((k, X))
        return sorted(out)

    def pairs(self) -> int:
        return sum(X.bit_count() for X in self.X.values())


class PawnEndings:
    """An exit for the search: pawn endings solved on the spot with cells."""

    def __init__(self, limit=4000):
        self.held = Cells()
        self.seen: set[tuple] = set()
        self.limit = limit
        self.__name__ = "cells"

    def __call__(self, b: chess.Board) -> bool:
        if b.occupied & ~(b.kings | b.pawns) or b.clean_castling_rights():
            return False
        cell, K = split(b)
        if gone(cell[0], self.held.a):
            return False
        if cell not in self.seen:
            try:
                new = pool(b, limit=self.limit)
            except MemoryError:
                self.seen.add(cell)
                return False
            self.seen |= new.X.keys()
            new.shrink()
            for c, X in new.X.items():
                self.held.X[c] = self.held.X.get(c, 0) | X
        return bool(self.held.X.get(cell, 0) & K)

    def certificate(self, leaves: list[chess.Board]) -> list[tuple[int, int]]:
        assert all(self(b) for b in leaves)
        out = self.held.extract_all([split(b) for b in leaves])
        assert not out.closed()
        return out.rows()


def positions(cells: Cells):
    """The key of every position a set of cells holds."""
    for k, X in cells.rows():
        while X:
            low = X & -X
            i = low.bit_length() - 1
            yield k + (1 << 12 + 4 * (i >> 6)) + (7 << 12 + 4 * (i & 63))
            X ^= low


def split(b: chess.Board) -> tuple[tuple, int]:
    """A position as its cell and one pair of kings."""
    w, k = b.king(W), b.king(B)
    S = drop(freeze(b), w, k)
    ep = b.ep_square if b.ep_square is not None and b.has_legal_en_passant() else None
    return (S, b.turn, ep), pair(w, k)


def pack(family: str) -> Cells:
    out = Cells()
    for k in read_tree(family, "Black"):
        cell, K = split(decode(k))
        out.X[cell] = out.X.get(cell, 0) | K
    return out


def pool(start: chess.Board, a=B, limit=10**6) -> Cells:
    """Every background play can reach while the defender never promotes and
    the attacker has not promoted, with every legal placement of the kings."""
    out = Cells(a)
    cell, _ = split(start)
    stack = [cell]
    while stack:
        cell = stack.pop()
        S, c, ep = cell
        if cell in out.X or gone(S, a) or any(x.upper() != "P" for _, x in S):
            continue
        if len(out.X) >= limit:
            raise MemoryError(f"more than {limit} cells")
        occ = occupied(S)
        X = FULL & ~(spread(W, occ) | spread(B, occ) | checked(S, not c))
        if ep is not None:
            X &= passing(S, c, ep)
        out.X[cell] = X
        stack += out.neighbors(cell)
    return out


STARTS = {
    "TwoPawn": "4k3/3p4/8/8/8/8/3P4/4K3 w - - 0 1",
    "Adjacent": "4k3/4p3/8/8/8/8/3P4/4K3 w - - 0 1",
    "FourPawn": "4k3/3pp3/8/8/8/8/3PP3/4K3 w - - 0 1",
}


def propose(family: str, mode: str, seconds: float = 60) -> tuple[Cells, dict]:
    start = chess.Board(STARTS[family])
    cell, K = split(start)
    if mode == "solve":
        held = pool(start)
        info = dict(pool_cells=len(held.X))
        info["tests"] = held.shrink()
        info["held_cells"], info["held_pairs"] = len(held.X), held.pairs()
        if not held.look(*cell) & K:
            raise ValueError("no such defense")
        info["dropped"] = held.trim(cell, K, seconds)
        out = held.extract(cell, K)
    else:
        out = pack(family)
        info = dict(stored_cells=len(out.X), stored_pairs=out.pairs())
        if mode == "prune":
            out = out.extract(cell, K)
    bad = out.closed()
    if bad:
        raise ValueError(f"{len(bad)} cells fail their test")
    return out, dict(info, cells=len(out.X), pairs=out.pairs())


if __name__ == "__main__":
    for f in STARTS:
        for mode in ("solve",):
            t = time.perf_counter()
            print(f, mode, propose(f, mode)[1], f"{time.perf_counter() - t:.1f} s", flush=True)
