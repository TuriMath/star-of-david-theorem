import Mathlib

/-!
# Star of David theorem — statement B (Gauss, blind formalizer)

Source (TuriMath/star-of-david-theorem#1, Wikipedia "Star of David theorem"; H. W. Gould,
Fibonacci Quarterly 10 (1972)):
> The greatest common divisors of the binomial coefficients forming each of the two triangles
> in the Star of David shape in Pascal's triangle are equal:
>
> gcd{ C(n−1, k−1), C(n, k+1), C(n+1, k) } = gcd{ C(n−1, k), C(n, k−1), C(n+1, k+1) }.

Mapping, one line per part of the quote:
* "n, k" (natural numbers, Gould's range)      ↦ `∀ n k : ℕ`, hypotheses `1 ≤ k` and `k < n`
   (`k < n` is `k ≤ n − 1`; together they force `n ≥ 2`, and the six coefficients surround the
   interior entry C(n, k))
* "C(a, b)"                                     ↦ `Nat.choose a b`
* "n − 1", "k − 1"                              ↦ `n - 1`, `k - 1` in ℕ (no truncation happens,
   since `1 ≤ k < n`)
* "gcd{ a, b, c }" of three naturals            ↦ `Nat.gcd (Nat.gcd a b) c`
* first triangle  C(n−1,k−1), C(n,k+1), C(n+1,k) ↦ left-hand side, in that order
* second triangle C(n−1,k), C(n,k−1), C(n+1,k+1) ↦ right-hand side, in that order
* "are equal"                                   ↦ `=` in ℕ

Elementary phrasing on purpose: two-argument `Nat.gcd` nested, no `Finset.gcd`, strict `k < n`
instead of `k ≤ n - 1`.
-/

namespace TuriMath.StarOfDavid.B

/-- Gould's Star of David theorem: for `1 ≤ k < n`, the gcd of the three binomial coefficients
of one triangle of the star around `C(n, k)` equals the gcd of the other three. -/
def Statement : Prop :=
  ∀ n k : ℕ, 1 ≤ k → k < n →
    Nat.gcd (Nat.gcd ((n - 1).choose (k - 1)) (n.choose (k + 1))) ((n + 1).choose k) =
      Nat.gcd (Nat.gcd ((n - 1).choose k) (n.choose (k - 1))) ((n + 1).choose (k + 1))

/-! ## Sanity section -/

/-- The hypotheses `1 ≤ k` and `k < n` can hold together (smallest case `n = 2, k = 1`). -/
example : 1 ≤ 1 ∧ 1 < 2 := by norm_num

/-- Under the hypotheses all six coefficients are positive, so no gcd is degenerate. -/
example (n k : ℕ) (h1 : 1 ≤ k) (h2 : k < n) :
    0 < (n - 1).choose (k - 1) ∧ 0 < n.choose (k + 1) ∧ 0 < (n + 1).choose k ∧
    0 < (n - 1).choose k ∧ 0 < n.choose (k - 1) ∧ 0 < (n + 1).choose (k + 1) := by
  refine ⟨Nat.choose_pos (by omega), Nat.choose_pos (by omega), Nat.choose_pos (by omega),
    Nat.choose_pos (by omega), Nat.choose_pos (by omega), Nat.choose_pos (by omega)⟩

/-! ## Concrete checks -/

-- n = 2, k = 1: {C(1,0), C(2,2), C(3,1)} = {1, 1, 3} and {C(1,1), C(2,0), C(3,2)} = {1, 1, 3}.
-- Both gcds are 1.
example : Nat.gcd (Nat.gcd (Nat.choose 1 0) (Nat.choose 2 2)) (Nat.choose 3 1) = 1 ∧
    Nat.gcd (Nat.gcd (Nat.choose 1 1) (Nat.choose 2 0)) (Nat.choose 3 2) = 1 := by decide

-- n = 9, k = 3 (around C(9,3) = 84): {C(8,2), C(9,4), C(10,3)} = {28, 126, 120}, gcd 2;
-- {C(8,3), C(9,2), C(10,4)} = {56, 36, 210}, gcd 2.
example : Nat.choose 8 2 = 28 ∧ Nat.choose 9 4 = 126 ∧ Nat.choose 10 3 = 120 ∧
    Nat.choose 8 3 = 56 ∧ Nat.choose 9 2 = 36 ∧ Nat.choose 10 4 = 210 := by decide
example : Nat.gcd (Nat.gcd 28 126) 120 = 2 ∧ Nat.gcd (Nat.gcd 56 36) 210 = 2 := by decide

-- The statement's own shape at n = 9, k = 3 (instantiating `n - 1`, `k - 1`, `k + 1`, `n + 1`).
example :
    Nat.gcd (Nat.gcd ((9 - 1).choose (3 - 1)) (Nat.choose 9 (3 + 1))) ((9 + 1).choose 3) =
      Nat.gcd (Nat.gcd ((9 - 1).choose 3) (Nat.choose 9 (3 - 1))) ((9 + 1).choose (3 + 1)) := by
  decide

-- n = 6, k = 3 (around C(6,3) = 20): {C(5,2), C(6,4), C(7,3)} = {10, 15, 35}, gcd 5;
-- {C(5,3), C(6,2), C(7,4)} = {10, 15, 35}, gcd 5.
example :
    Nat.gcd (Nat.gcd ((6 - 1).choose (3 - 1)) (Nat.choose 6 (3 + 1))) ((6 + 1).choose 3) = 5 ∧
      Nat.gcd (Nat.gcd ((6 - 1).choose 3) (Nat.choose 6 (3 - 1))) ((6 + 1).choose (3 + 1)) = 5 := by
  decide

-- n = 5, k = 2: {C(4,1), C(5,3), C(6,2)} = {4, 10, 15}, gcd 1; {C(4,2), C(5,1), C(6,3)} =
-- {6, 5, 20}, gcd 1.
example :
    Nat.gcd (Nat.gcd ((5 - 1).choose (2 - 1)) (Nat.choose 5 (2 + 1))) ((5 + 1).choose 2) = 1 ∧
      Nat.gcd (Nat.gcd ((5 - 1).choose 2) (Nat.choose 5 (2 - 1))) ((5 + 1).choose (2 + 1)) = 1 := by
  decide

end TuriMath.StarOfDavid.B
