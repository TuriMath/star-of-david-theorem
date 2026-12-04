import Theorems.StarOfDavid.A
import Theorems.StarOfDavid.B

namespace TuriMath.StarOfDavid

/-- A and B agree: same gcd identity, range `k + 1 ≤ n` vs `k < n` (equivalent in ℕ). -/
theorem equiv : A.Statement ↔ B.Statement := by
  unfold A.Statement B.Statement
  constructor
  · intro h n k hk hkn
    exact h n k hk (by omega)
  · intro h n k hk hkn
    exact h n k hk (by omega)

end TuriMath.StarOfDavid
