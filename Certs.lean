import Certs.Corner
import Certs.DPawn
import Certs.TwoPawn
import Certs.Adjacent

/-! # Certificates replayed by the kernel

Each module states a result for one start and proves it from a tree of
bounds that `lake exe endings` wrote. The kernel checks every entry of
every tree. See [BOUNDS.md](../BOUNDS.md#replaying-a-certificate-in-the-kernel).

- `Certs.Corner.solution`. King and a-pawn against a king in the corner is
  a draw.
- `Certs.DPawn.solution`. King and d-pawn against a king on its home
  square is a win for White.
- `Certs.TwoPawn.solution`. Kings on their home squares with a d-pawn each
  is a draw.
- `Certs.Adjacent.solution`. Kings on their home squares with a white
  d-pawn and a black e-pawn is a draw.

Two larger certificates take far longer to replay and are not imported
here. Build each by name.

- `Certs.ThreePawn.solution`. Pawns on d2 and e2 against a pawn on d7 is a
  win for White. `lake build Certs.ThreePawn` checks its 90,403 entries.
- `Certs.FourPawn.solution`. Pawns on d2 and e2 against pawns on d7 and e7
  is a draw. `lake build Certs.FourPawn` checks its 149,034 entries.
-/
