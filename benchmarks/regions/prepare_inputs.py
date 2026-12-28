# /// script
# requires-python = ">=3.10"
# dependencies = ["chess==1.11.2"]
# ///
"""Prepare research inputs. Python checks data quality. Lean must certify every claim."""
from collections import Counter, defaultdict
import argparse
import hashlib
import heapq
import json
from pathlib import Path

import chess

HERE = Path(__file__).resolve().parent
SOURCE = "a07142a313fca5cbcf3f417c490eea7478d692198bbd40356826f4ad9e60918e"
SEED = b"solve-chess/regions/v1"


def require(ok, message):
    if not ok:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def key(b):
    return tuple(b.fen(en_passant="legal").split()[:4])


def mirror(word):
    m = chess.Move.from_uci(word)
    return chess.Move(m.from_square ^ 56, m.to_square ^ 56, m.promotion).uci()


def split(direct):
    first, jump, *tail = direct.split()
    require(jump == "e7e5", "unexpected book reply")
    return " ".join(["e2e3", mirror(first), "e3e4", *map(mirror, tail)])


def replay(line, unique=False):
    b = chess.Board()
    seen = Counter([key(b)])
    for word in line.split():
        require(word != "0000", "null move")
        b.push_uci(word)
        k = key(b)
        seen[k] += 1
        require(seen[k] < (2 if unique else 5), "bad repetition count")
        require(b.halfmove_clock < 150, "automatic draw")
    require(b.is_valid() and any(b.legal_moves), "bad endpoint")
    return b


def draw(seed, n):
    i = 0
    while True:
        block = hashlib.sha256(SEED + seed + i.to_bytes(8, "big")).digest()
        i += 1
        yield int.from_bytes(block, "big") % n


def witness(b, label):
    # LegalReachable ignores repetition and clocks. Neither player tries to resist.
    numbers = draw(b"/witness/" + label.encode(), 2**64)
    for trial in range(240):
        p = b.copy(stack=False)
        line = []
        for _ in range(160):
            moves = sorted(p.legal_moves, key=chess.Move.uci)
            if not moves or p.is_insufficient_material():
                break
            if trial >= 12:
                promotions = [m for m in moves if m.promotion == chess.QUEEN]
                pawns = [m for m in moves if p.piece_type_at(m.from_square) == chess.PAWN]
                quiet = [m for m in moves if not p.is_capture(m)]
                moves = promotions or (pawns if next(numbers) % 2 else []) or quiet or moves
            if next(numbers) % 2 == 0:
                checks = [m for m in moves if p.gives_check(m)]
                moves = checks or moves
            m = moves[next(numbers) % len(moves)]
            line.append(m.uci())
            p.push(m)
            if p.is_checkmate():
                return " ".join(line)
    raise ValueError(f"No liveness witness for {label}. Keep the target and extend the search.")


def record(label, development, line, b):
    return dict(id=label, split="dev" if development else "test", prefix=line,
                fen=b.fen(en_passant="fen"), witness=witness(b, label))


def opening(source):
    raw = source.read_bytes().replace(b"\r\n", b"\n")
    require(digest(raw) == SOURCE, "wrong PR 18 input")
    buckets = defaultdict(list)
    rows = raw.splitlines()
    require(len(rows) == 927653, "wrong book size")
    for i, row in enumerate(rows, 1):
        token = row.split()[1]
        score = int(digest(SEED + b"/book/" + row), 16)
        heap = buckets[token]
        heapq.heappush(heap, (-score, -i, row))
        if len(heap) > 6:
            heapq.heappop(heap)
    require(len(buckets) == 20, "missing first move")
    for token, bucket in sorted(buckets.items()):
        for j, (_, neg_i, row) in enumerate(sorted(bucket, reverse=True)):
            clock, *words = row.decode("ascii").split()
            direct = " ".join(words)
            line = split(direct)
            b = replay(line, True)
            require(b.halfmove_clock == int(clock), "clock mismatch")
            item = record(f"book-{token.decode()}-{j}", j == 0, line, b)
            item.update(direct=direct, source_line=-neg_i, clock=int(clock))
            yield item


def endings():
    # Sample one game per accepted row. Keep every eligible target before searching for a witness.
    seen = set()
    for n in (8, 9, 10):
        for side in ("w", "b"):
            count = 0
            for attempt in range(2000):
                tag = f"pieces-{n}-{side}-{attempt}"
                numbers = draw(b"/" + tag.encode(), 2**64)
                b = chess.Board()
                line = []
                history = Counter([key(b)])
                for _ in range(220):
                    moves = sorted(b.legal_moves, key=chess.Move.uci)
                    if not moves or b.is_insufficient_material():
                        break
                    if b.occupied.bit_count() == n and b.turn == (side == "w"):
                        k = key(b)
                        balanced = all(b.occupied_co[c].bit_count() >= 3 and
                                       b.occupied_co[c] & ~(b.kings | b.pawns) for c in chess.COLORS)
                        if balanced and k not in seen:
                            seen.add(k)
                            yield record(tag, count < (4 if n == 8 else 3), " ".join(line), b)
                            count += 1
                        break
                    if b.occupied.bit_count() < n:
                        break
                    captures = [m for m in moves if b.is_capture(m)]
                    pool = captures if captures and next(numbers) % 4 != 0 else moves
                    m = pool[next(numbers) % len(pool)]
                    line.append(m.uci())
                    b.push(m)
                    k = key(b)
                    history[k] += 1
                    if history[k] >= 5 or b.halfmove_clock >= 150:
                        break
                if count == 20:
                    break
            require(count == 20, "missing endings stratum")


def check_mate(b, words):
    p = b.copy(stack=False)
    for m in words:
        require(m != "0000", "null move in witness")
        p.push_uci(m)
    require(p.is_checkmate(), "suffix does not establish liveness")


def validate(data, book):
    rows = [json.loads(s) for s in data.splitlines()]
    require(Counter(x["split"] for x in rows) == {"dev": 20, "test": 100}, "bad split")
    require(len({x["id"] for x in rows}) == 120, "duplicate ID")
    seen, counts = set(), Counter()
    for x in rows:
        b = replay(x["prefix"], book)
        require(b.fen(en_passant="fen") == x["fen"] and key(b) not in seen, "bad target")
        seen.add(key(b))
        suffix = x["witness"].split()
        check_mate(b, suffix)
        if book:
            direct = replay(x["direct"], True)
            require(split(x["direct"]) == x["prefix"] and b.turn, "bad split line")
            require(key(b) == key(direct.mirror()), "wrong reflected key")
            require(direct.halfmove_clock == x["clock"] == b.halfmove_clock, "wrong clock")
            check_mate(direct, map(mirror, suffix))
            stratum = x["direct"].split()[0]
        else:
            stratum = (b.occupied.bit_count(), b.turn)
            require(stratum[0] in (8, 9, 10), "wrong material count")
        counts[stratum, x["split"]] += 1
    if book:
        require(len(counts) == 40 and all(v == (1 if t == "dev" else 5)
                                         for (_, t), v in counts.items()), "book imbalance")
    else:
        for n in (8, 9, 10):
            for turn in chess.COLORS:
                d = 4 if n == 8 else 3
                require(counts[(n, turn), "dev"] == d and counts[(n, turn), "test"] == 20-d,
                        "endings imbalance")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--regenerate", type=Path, metavar="NEW_DIRECTORY")
    parser.add_argument("--source", type=Path, help="PR 18 remaining.tsv, needed to regenerate")
    args = parser.parse_args()
    require(chess.__version__ == "1.11.2", "use chess 1.11.2")
    if args.regenerate:
        require(args.source is not None, "provide --source to regenerate")
        args.regenerate.mkdir(exist_ok=False, parents=True)
    for name, book in [("opening.jsonl", True), ("endings.jsonl", False)]:
        if args.regenerate:
            items = opening(args.source) if book else endings()
            data = "".join(json.dumps(x, sort_keys=True, separators=(",", ":")) + "\n"
                           for x in items).encode()
            validate(data, book)
            (args.regenerate / name).write_bytes(data)
            if (HERE / name).exists():
                require(data == (HERE / name).read_bytes(), f"regeneration differs for {name}")
        else:
            data = (HERE / name).read_bytes()
            validate(data, book)
        print(f"{name}  {digest(data)}  20 dev, 100 test", flush=True)


if __name__ == "__main__":
    main()

