# Reusing a defense under different rights

The [sixth attack replay](sixth.md) left 977,237 requests for a
non-losing strategy. Keep every opening move fixed. **966,811 requests
remain** after removing 10,426 rows. We proved 151 defenses independent
of the remaining list. The value of the initial position is still unknown.

| Reason for removal | Distinct starts | What remains to prove |
| --- | ---: | --- |
| A closed strategy | 151 | Nothing for the requested non-loss. In 11 cases the defender can force a win. |
| More castling rights for White | 7,933 | Defend a retained position with those rights. |
| No en passant capture for Black | 1,436 | Defend a retained position without that option. |
| Both changes | 16 | Defend the position with both changes. |
| One more Black reply | 890 | Supply the retained answers used after White's possible moves. |

Each request uses the orientation with Black defending. Reflection
also gives a defense for White in the other opening. The halfmove
clock of a provider must be at most the requested clock. No estimate
of how long a player can survive replaces a full-game answer.

## A forced win within nine moves

| Black to move after 1.d3 e5 2.Qd2 Nc6 3.Kd1 Bb4 4.f4 Qh4 5.c4 Bxd2 6.d4 | White to move after 1.e3 d6 2.e4 Qd7 3.Nc3 Kd8 4.Bb5 f5 5.Qh5 c5 6.Bxd7 d5 |
| --- | --- |
| ![Black can force mate starting with Qe1+.](../docs/boards/reuse-nine.svg) | ![White can force mate starting with Qe8+.](../docs/boards/reuse-nine-split.svg) |

Both positions are first occurrences at clock zero, with no en passant
target. Only the side to move retains both castling rights. On the left,
6...Qe1+ forces 7.Kc2. One of the longest lines continues 7...Qxc1+
8.Kd3 Nb4+ 9.Ke4 Nf6+ 10.Kxe5 Nd3+ 11.exd3 Qe1+ 12.Ne2 Qxe2+
13.Kf5 Qg4+ 14.Ke5 Qxf4#. On the right, 7.Qe8+ forces 7...Kc7.

The generated `Win0.lean` covers all 16 branches of this strategy.
The kernel checks a bound of 17 plies, including the first move, in
each opening. A faster win may exist.

## An independent defense

| Black to move after 1.a3 e5 2.e4 Nc6 3.f3 Nb8 4.Ke2 Qh4 5.a4 Bc5 6.Ra2 | White to move after 1.e3 a6 2.e4 e5 3.Nc3 f6 4.Nb1 Ke7 5.Qh5 a5 6.Bc4 Ra7 |
| --- | --- |
| ![Black can play Qf2+ at clock two.](../docs/boards/reuse-check.svg) | ![White can play Qf7+ at clock two.](../docs/boards/reuse-check-split.svg) |

Both positions occur for the first time. Neither has an en passant
target. Only Black retains castling rights on the left and only White
on the right.

On the left, 6...Qf2+ forces 7.Kd3. After 7...Qd4+ the only move is
8.Ke2. Now 8...Qf2+ returns to the position after 6...Qf2+, with a
clock of seven instead of three. This is its second occurrence.
Black can repeat the defense as long as play continues. On the right
White can do the same starting with 7.Qf7+.

For reachability, 6...Qg3 7.d3 Qf2# gives a path to checkmate on the
left. White has to cooperate. This path establishes that the position
is live. The five positions in `Pair129.lean` separately establish the
non-loss against every legal response.

## When both rights change

| Request after 1.e3 e5 2.Qg4 Nc6 3.Ke2 Qf6 4.a3 Qd8 5.Ke1 e4 6.f4 | Retained after 1.e3 e5 2.Qe2 Bb4 3.Qg4 Nc6 4.a3 Bf8 5.f3 e4 6.f4 |
| --- | --- |
| ![Black to move with a legal en passant capture on f3.](../docs/boards/reuse-ep.svg) | ![Black to move without en passant. Both players retain both castling rights.](../docs/boards/reuse-rights.svg) |

Both clocks are zero and these are first occurrences. On the left,
White's king has moved and the pawn advanced two squares. On the
right, White kept both castling rights and advanced the pawn in two
moves. The boards have the same pieces, but the repetition keys differ.

Suppose Black can defend the position on the right. First remove the
extra castling rights for White. [The general proof](../SolveChess/Rights.lean)
shows that this can only remove White moves. It tracks which rights
survive each subsequent move. This argument uses a bound valid for
every history, so it never equates the two repetition keys.

Now restore Black's option to play 6...exf3 en passant. Black can
ignore it if the other position supplies a real move. The [transfer
check](../SolveChess/Reflect/Reuse.lean) rules out stalemate, bare
kings and a draw claim at the clock threshold. It checks that every
possible chosen reply stays legal, reaches the same key and allows
the required clock. [The kernel example](Reuse.lean) proves this
particular implication. The retained request remains open.

## What was checked

* The [search](reuse.cpp) tries checks for up to nine defender turns
  or allows one non-check per line for up to eight. A failed or
  capped search leaves the value open.
* For each of the 151 starts, the [proof generator](reuse_proof.py)
  emits a Lean theorem for both move orders. Each strategy handles
  every clock and history on its board. The combined defense covers
  5,531 distinct keys. Eleven strategies also force mate from the
  actual opening histories. Five win within 9 plies, one within 15
  and five within 17. These are upper bounds on time to mate.
* The [compiled Lean replay](../Reuse.lean) reads both move orders
  for the removed rows and their 15,153 retained providers. It
  checks 9,058 legal attacks after the 890 replies. Local returns
  can depend on one another. A grant of extra rights always needs
  an independent provider. The [second replay](reuse_audit.py)
  checks the output line by line with python-chess. Among the
  referenced rows, 26 endpoints recur in at least one history.
* The kernel checks the general reduction and individual strategy
  proofs. The count for the full list comes from running the two
  replays. A defense for all remaining requests would suffice for
  the opening argument. Whether they all admit one remains open.

## Reproduce

Run the first command for the 151 starts and four examples of
conditional reuse. It runs both checkers and kernel checks one
return, one win and the transfer above. The second command checks
every generated proof. After the [preceding replay](sixth.md#replay),
the third command also repeats the search on the whole list.

```sh
uv run --with chess==1.11.2 bash checks/reuse.sh python
KERNEL_JOBS=2 uv run --with chess==1.11.2 bash checks/reuse.sh python
uv run --with chess==1.11.2 bash checks/reuse.sh python .lake/sixth/remaining.tsv
```

The full run compares all 151 pairs and 11 win proofs with the
small run, then checks a digest of the remaining histories and clocks.
The manual workflow runs all three checks and publishes
`.lake/reuse/remaining.tsv` as `reuse-requests`.
