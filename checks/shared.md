# Which requests matter to the most first moves?

**Two requests together affect all 20 first moves.** We started with
all 939,667 requests available to the [opening search](minimum.md).
We let the search choose new replies from the same pool after each
removal. Both minimum lists give the same results.

| Requests withheld | First moves still covered |
| --- | ---: |
| None | 20 |
| Bishop capture only | 5 |
| Knight capture only | 5 |
| Both | 0 |

This is the smallest number of requests we can remove to leave no
first move covered in this search. For each minimum list, we tried
removing each of its 936,888 requests individually. Every removal
left at least five first moves covered. Restoring other requests can
only increase coverage. Removing a request outside a minimum list
leaves that whole list available.

The same twelve requests tied for the largest effect in both lists,
including the two below. Each shared request affected the same number
of first moves in both tests. The [castling alternatives](minimum.md#why-are-there-two-choices)
each affected seven first moves in the list that used them.

This calculation measures dependence on a fixed pool of candidate
positions and clock rules. A new reply outside the pool might avoid
either request. We have no proof that either player loses here.

## Bishop capture

| Black to move | White to move |
| --- | --- |
| ![Black has a bishop on b4 and no immediate check.](../docs/boards/compel-four.svg) | ![White has a bishop on b5 and no immediate check.](../docs/boards/compel-four-split.svg) |
| 1.c3 e5 2.e4 Nc6 3.h4 Nb8 4.b4 Nc6 5.a4 Bxb4 6.g4 | 1.e3 c6 2.e4 e5 3.Nc3 h5 4.Nb1 b5 5.Nc3 a5 6.Bxb5 g5 |

Each player to move has 33 legal moves. None gives check. Even
after the first move, a strategy that guarantees at least a draw
cannot rely on giving check on every subsequent turn. **The opponent
can force at least four moves without check within nine plies**,
counting the first move. The en passant targets are g3 and g6.

## Knight capture

| Black to move | White to move |
| --- | --- |
| ![Black has a knight on d4 and four immediate checks.](../docs/boards/compel-knight.svg) | ![White has a knight on d5 and four immediate checks.](../docs/boards/compel-knight-split.svg) |
| 1.a3 e5 2.d4 Nc6 3.h4 Qf6 4.e4 Qd8 5.c4 Nxd4 6.f4 | 1.e3 a6 2.e4 d5 3.Nc3 h5 4.Qf3 e5 5.Qd1 c5 6.Nxd5 f5 |

Here each player to move has 37 legal moves, including four checks.
For any strategy guaranteeing at least a draw, **the opponent can
force at least three moves without check within 11 plies**.
The en passant targets are f3 and f6.

In all four diagrams, the clock is zero, both sides retain both
castling rights and no en passant capture is legal. No position key
has occurred twice in any of the four histories.

## What the replays establish

The [Lean theorem](../SolveChess/Reflect/Compel.lean) applies to
every strategy that guarantees at least a draw. For each such
strategy there is a legal continuation with the stated number of
non-checks. Other lines may need fewer. Whether any such strategy
exists remains open.

| Request | Replies checked per order | Live endpoints per order |
| --- | ---: | ---: |
| [Bishop capture](compel-four.tsv) | 26,161 | 24,674 |
| [Knight capture](compel-knight.tsv) | 15,435 | 14,455 |

[Compiled Lean](../CompelReplay.lean) and [python-chess](compel.py)
check both move orders. The reply trees exclude early draw claims
and cover every way to stay within the proposed limit on non-checks.
A cooperative continuation to mate makes sure that each endpoint
is still playable. A reply that ends the game immediately cannot
be used as one of those endpoints.

Run `bash checks/rejoin.sh python3` followed by
`bash checks/compel.sh python3` with `chess==1.11.2` for the trees.
The full [minimum search](minimum.md#reproduce-the-results) tests
removing these two requests together and individually on all three
lists. To repeat the slower scan over every single removal in
both minimum lists, run the following after that search.

```sh
out=.lake/minimum/full
for choice in omit0 omit1; do
    rows="$out/$choice.out"
    .lake/minimum/search --probe "$rows" "$out/$choice.pool" "$rows" \
        > "$out/$choice.impact.tsv"
done
```

The first column counts uncovered first moves. The pool includes
the White turns from omitted paths so every test has the same
candidate positions.
