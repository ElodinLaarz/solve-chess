import SolveChess.Basic
import SolveChess.Rules
import SolveChess.Game
import SolveChess.Termination
import SolveChess.Solution
import SolveChess.BareKings
import SolveChess.Defense
import SolveChess.DefenseSearch
import SolveChess.Corner
import SolveChess.Examples
import SolveChess.Frozen
import SolveChess.FrozenPlay
import SolveChess.Phase
import SolveChess.PhaseBounds
import SolveChess.Roadmap
import SolveChess.ClockProfile
import SolveChess.ClockExamples
import SolveChess.Bounds
import SolveChess.BoundPlay
import SolveChess.BoundTable
import SolveChess.BoundExamples
import SolveChess.LoneKing
import SolveChess.BoundRules
import SolveChess.DrawExamples
import SolveChess.Exact
import SolveChess.TableIndex
import SolveChess.FastMoves
import SolveChess.OpeningCertificate
import SolveChess.Forward
import SolveChess.Frontier
import SolveChess.Horizon.Extend
import SolveChess.Shelter.Cuts
import SolveChess.Fifth.Join
import SolveChess.Horizon.Extra
import SolveChess.Horizon.Requests
import SolveChess.Horizon.Replies
import SolveChess.Horizon.CounterPlay
import SolveChess.Horizon.Packing
import SolveChess.Perpetual
import SolveChess.Perpetual.Search
import SolveChess.Contact.Window
import SolveChess.Reflect.ForcedReset
import SolveChess.Reflect.Script
import SolveChess.Reflect.FollowUp
import SolveChess.Reflect.OneEscape
import SolveChess.Contact.Refute
import SolveChess.Contact.Fallback
import SolveChess.Contact.MateTwo
import SolveChess.Entry.Play
import SolveChess.Tempo.Play
import SolveChess.ForwardExamples
import SolveChess.ExactComplete
import SolveChess.Reflect.Bounds
import SolveChess.Reflect.FirstCheck
import SolveChess.Reflect.FinishZone
import SolveChess.Reflect.Protected
import SolveChess.PawnDefense
import SolveChess.Minor
import SolveChess.MaterialDraw
import SolveChess.Wall.Bound
import SolveChess.Prune
import SolveChess.Bands
import SolveChess.SparseBands
import SolveChess.Duel
import SolveChess.Duel.Route
import SolveChess.Replay
import SolveChess.ReplayParts
import SolveChess.Reflect.ReplayParts
import SolveChess.ReplayExamples

/-!
# SolveChess: A Lean 4 Formalization of Weakly Solving Chess

This library formalizes what it means to **weakly solve chess** under the
2023 FIDE Laws of Chess (excluding clocks, resignations, agreed draws, and
tournament procedures):

- `SolveChess.Basic`: Board, pieces, squares, castling rights, positions, moves.
- `SolveChess.Rules`: Legal moves, duplicate-free move generation, check,
  checkmate (Art. 5.1.1), stalemate (Art. 5.2.1), dead positions
  (Art. 5.2.2), and position repetition identity (Art. 9.2.3).
- `SolveChess.Game`: Certified replay, halfmove clock, repetition history,
  automatic game endings (fivefold repetition Art. 9.6.1, 75-move rule Art. 9.6.2
  with checkmate precedence), and claimable draws with or without a declared move
  (Art. 9.2, 9.3).
- `SolveChess.Termination`: Proof that every legal move from an ongoing state
  strictly decreases `stateMeasure`, establishing finite termination of chess.
- `SolveChess.Solution`: `Strategy`, `Guarantees`, `WeakSolution`, `UltraWeakSolution`,
  `StrongSolution`, head-to-head soundness (`guarantees_vs_guarantees`), uniqueness of
  the solved outcome (`WeakSolution.outcome_unique`), and Zermelo's determinacy theorem
  for 2023 FIDE chess. `exists_weakSolution`, `exists_strongSolution` and
  `exists_unique_gameValue` use `Classical.choice` and leave the opening result unknown.
- `SolveChess.BareKings` proves that nonadjacent kings alone are a dead position.
- `SolveChess.Defense` checks finite tables and proves a non-losing guarantee.
- `SolveChess.DefenseSearch` finds the greatest certifiable region within a seed.
- `SolveChess.Corner` verifies Black's defense against a white a-pawn.
- `SolveChess.Frozen` searches with a fixed set of previously repeated keys.
- `SolveChess.FrozenPlay` proves the search exact and produces strategies
  that need no further history updates. The opening search remains infeasible.
- `SolveChess.Phase` characterizes opening wins and defenses by sets of
  positions closed under bounded play to the next pawn move or capture.
- `SolveChess.PhaseBounds` constructs covers from local clock bounds
  and checked defense tables.
- `SolveChess.Roadmap` states opening goals and bounds reduced search paths.
- `SolveChess.ClockProfile` encodes the result for all clocks in a byte.
- `SolveChess.ClockExamples` classifies a queen ending for every clock and history.
- `SolveChess.Bounds` proves that bounds on the last winning clock can be checked
  one position at a time.
- `SolveChess.BoundPlay` plays from such bounds without searching.
- `SolveChess.BoundTable` checks finite tables through an untrusted index.
- `SolveChess.BoundExamples` certifies a queen ending on both sides of its clock boundary.
- `SolveChess.LoneKing` proves that a side with only a king never wins.
- `SolveChess.BoundRules` combines rules, tables and the earlier defense tables.
- `SolveChess.DrawExamples` gives complete draws for the queen ending and the corner defense.
- `SolveChess.Exact` checks exact tables with one move list and one lookup per move.
- `SolveChess.TableIndex` indexes a table by a hash that needs no proof.
- `SolveChess.FastMoves` generates the same legal moves from each piece's reachable squares.
- `SolveChess.OpeningCertificate` turns a checked win or pair of defenses into playable strategies.
- `SolveChess.Forward` searches for certificates from the opening with explicit resource limits.
- `SolveChess.Frontier` adds forward search results to previously checked defenses.
- `SolveChess.Horizon` bounds how quickly either side can force mate.
- `SolveChess.Horizon.Join` switches from a checked policy to an existing defense.
- `SolveChess.Horizon.Continuation` characterizes which bounded defenses can be extended.
- `SolveChess.Horizon.Cuts` checks clock requests after transpositions.
- `SolveChess.Horizon.Extend` checks a further reply and every following attack.
- `SolveChess.Horizon.Direct` shows that a winning attacker can avoid offering any return.
- `SolveChess.Horizon.Return` plays the defense on prefixes retained by that rule.
- `SolveChess.Horizon.Minimum` reduces the test to the smallest clock at each key.
- `SolveChess.Horizon.Requests` verifies coverage by a proposed list of keys and clocks.
- `SolveChess.Horizon.Replies` reconstructs a defense from a table of attacking turns.
- `SolveChess.Horizon.CounterPlay` turns a short counterattack into an executable win.
- `SolveChess.Horizon.Packing` proves lower bounds on exit counts for fixed internal rows.
- `SolveChess.Reflect.Bounds` transfers clock bounds and winning tests across colors.
- `SolveChess.Reflect.Choice` constrains both players' opening moves in a separate build.
- `SolveChess.Reflect.Trap` verifies a forced mate in both move orders in a separate build.
- `SolveChess.Reflect.Table` constructs both defenses from a single checked table and exit bounds.
- `SolveChess.Reflect.Paired` lets each exit use a proof from either of its two move orders.
- `SolveChess.Reflect.QueenResult` solves 289 pairs of opening positions in a separate build.
- `SolveChess.Horizon.Close` rules out captures, blocks and king escapes for a family of mates.
- `SolveChess.Reflect.Develop` checks a table with early mates, turn counts and clocks.
- `SolveChess.Reflect.Deadline` reduces any early forced win to a mate at an exit.
- `SolveChess.Reflect.Play` plays both finite defenses from the table and a bounded search.
- `SolveChess.Reflect.ReachExit` follows a winning strategy from the start to a listed exit.
- `SolveChess.Reflect.Pressure` tests how often that strategy must play without check.
- `SolveChess.Reflect.EarlyResult` forces three non-checks by the fourth turn in a separate build.
- `SolveChess.Reflect.FirstCheck` turns a failed check search into a line without checks.
- `SolveChess.Reflect.FinishZone` turns counterattack proofs into a reusable defense at every clock.
- `SolveChess.Reflect.Protected` plays both colors from an independently closed table.
- `SolveChess.Reflect.FinishResult` solves 14 pairs of exits in a separate build.
- `SolveChess.Reflect.GuardResult` proves the revised e-file counterattacks in a separate build.
- `SolveChess.Reflect.LineResult` solves 149 pairs of e-file positions in a separate build.
- `SolveChess.Reflect.Sixth` checks a shared table of mating deadlines and returns to the book.
- `SolveChess.Reflect.SixthData` proves exact choices at two pairs in a separate build.
- `SolveChess.Reflect.Guided` turns shared mating scores into full-game defenses at every clock.
- `SolveChess.Reflect.PromotionPair` proves that a remaining opening pair permits promotion after every reply.
- `SolveChess.Reflect.ConvergeData` finds a value-preserving queen block in fifteen pairs.
- `SolveChess.Reflect.ConvergePlay` combines defenses when several routes reach one position.
- `SolveChess.Reflect.Allowance` rules out short wins with a limited number of non-checks.
- `SolveChess.Reflect.AllowanceLoop` uses repeated positions to rule out restricted wins at any deadline.
- `SolveChess.Reflect.Rejoin` uses a defense in either opening order at each request.
- `SolveChess.Reflect.Compel` forces non-checks even against a player seeking a draw.
- `SolveChess.Reflect.InterceptPlay` characterizes when a chosen reply works in both games.
- `SolveChess.Reflect.AdvanceBook` removes verified wins and shared attacks from those conditions.
- `SolveChess.Reflect.Exchange` checks whether a reply can preserve material through one exchange.
- `SolveChess.Reflect.Delay` proves a single check can delay a forced promotion by one turn.
- `SolveChess.Reflect.Twice` tests whether a defense can stop promotion for two or three opposing turns.
- `SolveChess.Reflect.Third` combines two check orders to prove a sharp promotion deadline.
- `SolveChess.Reflect.Marked` bounds non-checks on every line of a ranked winning strategy.
- `SolveChess.Perpetual` proves draws where leaving a region allows immediate mate.
- `SolveChess.Perpetual.Search` discovers forced cycles and checks the recorded moves.
- `SolveChess.Perpetual.Knights` solves a live 32-piece position in a separate build.
- `SolveChess.Horizon.Result` verifies the opening bounds in a separate build.
- `SolveChess.Shelter.Play` rules out immediate mate on a family of partially specified boards.
- `SolveChess.Shelter.Cuts` checks continuations after changing defenses.
- `SolveChess.Shelter.Result` verifies both fourth-move bounds in a separate build.
- `SolveChess.Contact.Necessary` forces any opening win to survive a capture.
- `SolveChess.Contact.Window` proves how much history to keep after any pawn move or capture.
- `SolveChess.Reflect.EntryClock` transfers mate deadlines across clock resets.
- `SolveChess.Reflect.ForcedReset` tests arrivals where every opposing reply resets the clock.
- `SolveChess.Reflect.Script` checks one response tree across different starting boards.
- `SolveChess.Reflect.FollowUp` checks two prescribed moves and removes proved mates after the escape.
- `SolveChess.Reflect.OneEscape` proves when a single escape decides a chosen pawn move or capture.
- `SolveChess.Contact.Criterion` characterizes when the defense has a non-losing continuation.
- `SolveChess.Contact.Refute` checks attacks against whole families of defenses.
- `SolveChess.Contact.Choice` and `Counter` test the knight defense in separate builds.
- `SolveChess.Contact.Fallback` limits what can change when replacing losing captures.
- `SolveChess.Contact.MateTwo` verifies a capture and a common mate after every reply.
- `SolveChess.Contact.Deflect` and `Limit` check the revised defenses in separate builds.
- `SolveChess.Entry.Necessary` proves that any forced win must survive losing a piece.
- `SolveChess.Entry.Play` tests a defense based on checked captures with 15 attackers left.
- `SolveChess.Entry.Rook` and `Center` test two choices before that capture in separate builds.
- `SolveChess.Entry.Result` rules out the whole restriction in a separate build.
- `SolveChess.Fifth.Sound` checks fifth-turn defenses. `Fifth.Result` replays both in a separate build.
- `SolveChess.Fifth.Reduced` applies the minimum-clock criterion to both openings in a separate build.
- `SolveChess.Fifth.Diagonal` proves unique defenses through turn six on two lines in a separate build.
- `SolveChess.Tempo.Play` plays the opening up to a capture with a checked continuation.
- `SolveChess.Tempo.Result` proves sharp deadlines for that capture in a separate build.
- `SolveChess.ForwardExamples` replays a forced win after four opening plies.
- `SolveChess.ExactComplete` proves completeness for exact tables closed under legal moves.
- `SolveChess.PawnDefense` verifies an extracted 251-entry defense and proves a draw.
- `SolveChess.Minor` proves that kings and at most one minor cannot reach mate after a legal move.
- `SolveChess.MaterialDraw` plays from two defenses using proved material rules as exits.
- `SolveChess.Wall.Bound` adds closed regions of dead positions to both defenses.
- `SolveChess.Wall.Choice` compares two reachable 20-piece boards in a separate build.
- `SolveChess.Prune` proposes smaller defense tables by deleting rows.
- `SolveChess.Bands` checks groups of king placements with shared material.
- `SolveChess.Support` checks attacks and moves from a list containing all occupied squares.
- `SolveChess.SparseBands` proves that sparse checks suffice for the group checker.
- `SolveChess.Duel` stores both defenses for the two-pawn start.
- `SolveChess.Duel.Route` replays legal exchanges from the opening to the two-pawn game.
- `SolveChess.Duel.Proof` checks both defenses in a separate build.
- `SolveChess.Replay` stores a certificate as a search tree of position codes that the
  kernel can check entry by entry.
- `SolveChess.ReplayParts` links separately checked defenses, including circular dependencies.
- `SolveChess.Reflect.ReplayParts` applies the linked strategies at both opening histories.
- `SolveChess.ReplayExamples` replays the queen ending from trees and rejects damaged copies.
- `SolveChess.Examples`: Executable strategies with proofs for a mate in one and a draw,
  plus checks for special moves, automatic endings, and draw claims.
-/
