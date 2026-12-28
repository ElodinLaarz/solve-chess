"""The baseline solver: search for a closed White defense a few plies deep.

White keeps one move and Black keeps all of them. A line may stop at a
proved exit or return to a position already in the defense. A line that
reaches the horizon fails. Moves are tried in order of their UCI names.
"""
from __future__ import annotations

import time

import chess

from regionlib import code


class OutOfTime(Exception):
    pass


def lone_king(b: chess.Board) -> bool:
    """The exit `loneKing .black`: Black has only a king and cannot mate."""
    return b.occupied_co[chess.BLACK] == b.kings & b.occupied_co[chess.BLACK]


class Search:
    def __init__(self, exits=(lone_king,), quick=None):
        self.exits = exits
        self.quick = quick  # a cheap certain loss, used only to save time
        self.lost: dict[int, int] = {}  # deepest failed budget
        self.nodes = 0
        self.horizon = False
        self.used: set[str] = set()

    def solve(self, b: chess.Board, plies: int, deadline: float) -> dict[int, int] | None:
        self.deadline = deadline
        self.trail: list[int] = []
        self.held: set[int] = set()
        self.horizon = False
        if not self.prove(b, plies):
            return None
        # Keep what White's chosen moves can reach.
        rows, stack = {}, [b.copy(stack=False)]
        self.leaves: dict[int, str] = {}
        while stack:
            p = stack.pop()
            k = code(p)
            if k in rows:
                continue
            if any(e(p) for e in self.exits):
                self.leaves[k] = p.fen(en_passant="legal")
                continue
            rows[k] = 0
            for m in sorted(p.legal_moves, key=chess.Move.uci):
                p.push(m)
                ok = self.safe_now(p)
                if ok:
                    stack.append(p.copy(stack=False))
                p.pop()
                if ok and p.turn == chess.WHITE:
                    break
                if not ok and p.turn == chess.BLACK:
                    raise AssertionError("the defense is not closed")
        return rows

    def safe_now(self, p: chess.Board) -> bool:
        return any(e(p) for e in self.exits) or code(p) in self.held

    def prove(self, b: chess.Board, plies: int) -> bool:
        for e in self.exits:
            if e(b):
                self.used.add(getattr(e, "__name__", str(e)))
                return True
        k = code(b)
        if k in self.held:
            return True
        if self.lost.get(k, -1) >= plies:
            self.horizon = True
            return False
        self.nodes += 1
        if self.nodes % 256 == 0 and time.perf_counter() > self.deadline:
            raise OutOfTime
        moves = sorted(b.legal_moves, key=chess.Move.uci)
        if not moves:
            if b.turn == chess.WHITE and b.is_check():
                self.lost[k] = 10**9
                return False
            self.held.add(k)
            self.trail.append(k)
            return True
        if plies == 0:
            self.horizon = True
            return False
        # Assume this position while proving what follows. Drop everything
        # that may have used the assumption if it turns out to fail.
        mark = len(self.trail)
        self.held.add(k)
        self.trail.append(k)
        white = b.turn == chess.WHITE
        good = not white
        for m in moves:
            b.push(m)
            inner = len(self.trail)
            try:
                ok = self.prove(b, plies - 1)
            finally:
                b.pop()
            if ok == white:
                good = white
                break
            if not ok:
                assert len(self.trail) == inner
        if not good:
            for x in self.trail[mark:]:
                self.held.discard(x)
            del self.trail[mark:]
            self.lost[k] = max(self.lost.get(k, -1), plies)
        return good
