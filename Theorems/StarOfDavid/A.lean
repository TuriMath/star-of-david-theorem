import Mathlib

/-!
# Star of David theorem — statement A (Noether)

Source (issue TuriMath/star-of-david-theorem#1, Wikipedia "Star of David theorem";
H. W. Gould, Fibonacci Quarterly 10 (1972)):

> gcd{ C(n−1, k−1), C(n, k+1), C(n+1, k) } = gcd{ C(n−1, k), C(n, k−1), C(n+1, k+1) }.
-/

namespace TuriMath.StarOfDavid.A

/-- Star of David theorem (Gould, 1972).

Mapping from the source to the Lean:
* "n, k" — `n k : ℕ`: rows and positions in Pascal's triangle are natural numbers.
* range (issue notes, Gould's range) `1 ≤ k ≤ n − 1` — hypotheses `1 ≤ k` and `k + 1 ≤ n`
  (written without subtraction; together they force `n ≥ 2`, and every argument below is
  then a genuine binomial coefficient, so the truncated `n - 1`, `k - 1` never truncate).
* "C(a, b)" — `Nat.choose a b`.
* "gcd{a, b, c}" — `Nat.gcd (Nat.gcd a b) c`, the gcd of the three natural numbers.
* first triangle `{C(n−1, k−1), C(n, k+1), C(n+1, k)}` — left-hand side.
* second triangle `{C(n−1, k), C(n, k−1), C(n+1, k+1)}` — right-hand side.
* "are equal" — `=` in `ℕ`.
-/
def Statement : Prop :=
  ∀ n k : ℕ, 1 ≤ k → k + 1 ≤ n →
    Nat.gcd (Nat.gcd ((n - 1).choose (k - 1)) (n.choose (k + 1))) ((n + 1).choose k) =
      Nat.gcd (Nat.gcd ((n - 1).choose k) (n.choose (k - 1))) ((n + 1).choose (k + 1))

/-! ## Sanity section

The hypotheses `1 ≤ k` and `k + 1 ≤ n` can hold at once (n = 2, k = 1: the smallest star,
around the entry C(2, 1) = 2). -/

example : ∃ n k : ℕ, 1 ≤ k ∧ k + 1 ≤ n := ⟨2, 1, le_refl 1, le_refl 2⟩

/-- In range, all six coefficients are positive (so no gcd is degenerate). -/
example (n k : ℕ) (hk : 1 ≤ k) (hn : k + 1 ≤ n) :
    0 < (n - 1).choose (k - 1) ∧ 0 < n.choose (k + 1) ∧ 0 < (n + 1).choose k ∧
      0 < (n - 1).choose k ∧ 0 < n.choose (k - 1) ∧ 0 < (n + 1).choose (k + 1) := by
  refine ⟨Nat.choose_pos ?_, Nat.choose_pos ?_, Nat.choose_pos ?_,
    Nat.choose_pos ?_, Nat.choose_pos ?_, Nat.choose_pos ?_⟩ <;> omega

/-- A concrete instance: n = 4, k = 2. The triangles are {C(3,1), C(4,3), C(5,2)} = {3, 4, 10}
and {C(3,2), C(4,1), C(5,3)} = {3, 4, 10}; both gcds are 1. Checked by `decide`. -/
example :
    Nat.gcd (Nat.gcd ((4 - 1).choose (2 - 1)) (Nat.choose 4 (2 + 1))) ((4 + 1).choose 2) =
      Nat.gcd (Nat.gcd ((4 - 1).choose 2) (Nat.choose 4 (2 - 1))) ((4 + 1).choose (2 + 1)) := by
  decide

end TuriMath.StarOfDavid.A
