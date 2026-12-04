import Theorems.StarOfDavid.A

/-!
# Star of David theorem — proof (Euler)

Write `a = k`, `b = n - k`, `Z = C(n+1,k+1)`, `m = (b+1)·n·(n+1)`. Factorials give
`m·x = Z·t` for each of the six binomials `x` with an explicit polynomial `t`:
the first triangle has `t = (a(a+1)(b+1), (a+b)b(b+1), (a+b)(a+b+1)(a+1))`, the second
`t = ((a+1)b(b+1), (a+b)a(a+1), (a+b)(a+b+1)(b+1))`. So the claim reduces to the equality of the
gcds of these two polynomial triples, which is proved prime by prime (p-adic valuations, using
that each pair of consecutive integers is not both divisible by `p`, and ultrametric
inequalities for `γ = α+β`, `γ' = α'+β = α+β'`).
-/

open Nat

namespace TuriMath.StarOfDavid

private lemma consec (p x : ℕ) (hp : p.Prime) (_hx : x ≠ 0) :
    x.factorization p = 0 ∨ (x + 1).factorization p = 0 := by
  by_contra h
  push Not at h
  have h1 : p ∣ x := Nat.dvd_of_factorization_pos h.1
  have h2 : p ∣ x + 1 := Nat.dvd_of_factorization_pos h.2
  have := (Nat.dvd_add_right h1).mp h2
  exact hp.one_lt.ne' (Nat.dvd_one.mp this)

/-- `z = x + y` gives the three ultrametric inequalities on `p`-adic valuations. -/
private lemma ultra (p x y z : ℕ) (hp : p.Prime) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (h : x + y = z) :
    min (x.factorization p) (y.factorization p) ≤ z.factorization p ∧
    min (z.factorization p) (x.factorization p) ≤ y.factorization p ∧
    min (z.factorization p) (y.factorization p) ≤ x.factorization p := by
  have key : ∀ u : ℕ, u ≠ 0 → ∀ m, m ≤ u.factorization p ↔ p ^ m ∣ u := fun u hu m =>
    (hp.pow_dvd_iff_le_factorization hu).symm
  refine ⟨?_, ?_, ?_⟩
  · rw [key z hz]
    have a1 : p ^ (min (x.factorization p) (y.factorization p)) ∣ x :=
      (key x hx _).mp (min_le_left _ _)
    have a2 : p ^ (min (x.factorization p) (y.factorization p)) ∣ y :=
      (key y hy _).mp (min_le_right _ _)
    exact h ▸ dvd_add a1 a2
  · rw [key y hy]
    have a1 : p ^ (min (z.factorization p) (x.factorization p)) ∣ z :=
      (key z hz _).mp (min_le_left _ _)
    have a2 : p ^ (min (z.factorization p) (x.factorization p)) ∣ x :=
      (key x hx _).mp (min_le_right _ _)
    have a1' : p ^ (min (z.factorization p) (x.factorization p)) ∣ x + y := by rw [h]; exact a1
    exact (Nat.dvd_add_right a2).mp a1'
  · rw [key x hx]
    have a1 : p ^ (min (z.factorization p) (y.factorization p)) ∣ z :=
      (key z hz _).mp (min_le_left _ _)
    have a2 : p ^ (min (z.factorization p) (y.factorization p)) ∣ y :=
      (key y hy _).mp (min_le_right _ _)
    have a1' : p ^ (min (z.factorization p) (y.factorization p)) ∣ x + y := by rw [h]; exact a1
    exact (Nat.dvd_add_left a2).mp a1'

private lemma val (A A' B B' C C' : ℕ) (c1 : A = 0 ∨ A' = 0) (c2 : B = 0 ∨ B' = 0)
    (c3 : C = 0 ∨ C' = 0)
    (u1 : min A B ≤ C ∧ min C A ≤ B ∧ min C B ≤ A)
    (u2 : min A' B ≤ C' ∧ min C' A' ≤ B ∧ min C' B ≤ A')
    (u3 : min A B' ≤ C' ∧ min C' A ≤ B' ∧ min C' B' ≤ A) :
    min (min (A + A' + B') (C + B + B')) (C + C' + A') =
      min (min (A' + B + B') (C + A + A')) (C + C' + B') := by
  obtain ⟨u1a, u1b, u1c⟩ := u1
  obtain ⟨u2a, u2b, u2c⟩ := u2
  obtain ⟨u3a, u3b, u3c⟩ := u3
  rcases c1 with h1 | h1 <;> rcases c2 with h2 | h2 <;> rcases c3 with h3 | h3 <;>
    subst_vars <;> omega

private lemma gcd3_eq (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    Nat.gcd (Nat.gcd (a * (a + 1) * (b + 1)) ((a + b) * b * (b + 1)))
        ((a + b) * (a + b + 1) * (a + 1)) =
      Nat.gcd (Nat.gcd ((a + 1) * b * (b + 1)) ((a + b) * a * (a + 1)))
        ((a + b) * (a + b + 1) * (b + 1)) := by
  have n1 : a ≠ 0 := by omega
  have n2 : a + 1 ≠ 0 := by omega
  have n3 : b ≠ 0 := by omega
  have n4 : b + 1 ≠ 0 := by omega
  have n5 : a + b ≠ 0 := by omega
  have n6 : a + b + 1 ≠ 0 := by omega
  apply Nat.eq_of_factorization_eq
  · positivity
  · positivity
  intro p
  by_cases hp : p.Prime
  swap
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  rw [Nat.factorization_gcd (by positivity)
      (by positivity),
    Nat.factorization_gcd (by positivity) (by positivity),
    Nat.factorization_gcd (by positivity)
      (by positivity),
    Nat.factorization_gcd (by positivity) (by positivity)]
  simp only [Finsupp.inf_apply]
  rw [Nat.factorization_mul (by positivity) n4, Nat.factorization_mul n1 n2,
    Nat.factorization_mul (by positivity) n4, Nat.factorization_mul n5 n3,
    Nat.factorization_mul (by positivity) n2, Nat.factorization_mul n5 n6,
    Nat.factorization_mul (by positivity) n4, Nat.factorization_mul n2 n3,
    Nat.factorization_mul (by positivity) n2, Nat.factorization_mul n5 n1,
    Nat.factorization_mul (by positivity) n4, Nat.factorization_mul n5 n6]
  simp only [Finsupp.add_apply]
  have c1 := consec p a hp n1
  have c2 := consec p b hp n3
  have c3 := consec p (a + b) hp n5
  have u1 := ultra p a b (a + b) hp n1 n3 n5 rfl
  have u2 := ultra p (a + 1) b (a + b + 1) hp n2 n3 n6 (by omega)
  have u3 := ultra p a (b + 1) (a + b + 1) hp n1 n4 n6 (by omega)
  exact val _ _ _ _ _ _ c1 c2 c3 u1 u2 u3

/-- The six binomials, scaled. -/
private lemma ids (p q : ℕ) :
    ((q + 2) * (p + q + 2) * (p + q + 3)) * (p + q + 1).choose p =
      (p + q + 3).choose (p + 2) * ((p + 1) * (p + 2) * (q + 2)) ∧
    ((q + 2) * (p + q + 2) * (p + q + 3)) * (p + q + 2).choose (p + 2) =
      (p + q + 3).choose (p + 2) * ((p + q + 2) * (q + 1) * (q + 2)) ∧
    ((q + 2) * (p + q + 2) * (p + q + 3)) * (p + q + 3).choose (p + 1) =
      (p + q + 3).choose (p + 2) * ((p + q + 2) * (p + q + 3) * (p + 2)) ∧
    ((q + 2) * (p + q + 2) * (p + q + 3)) * (p + q + 1).choose (p + 1) =
      (p + q + 3).choose (p + 2) * ((p + 2) * (q + 1) * (q + 2)) ∧
    ((q + 2) * (p + q + 2) * (p + q + 3)) * (p + q + 2).choose p =
      (p + q + 3).choose (p + 2) * ((p + q + 2) * (p + 1) * (p + 2)) ∧
    ((q + 2) * (p + q + 2) * (p + q + 3)) * (p + q + 3).choose (p + 2) =
      (p + q + 3).choose (p + 2) * ((p + q + 2) * (p + q + 3) * (q + 2)) := by
  have F : ∀ n k : ℕ, k ≤ n → (n.choose k : ℚ) = n ! / (k ! * (n - k)!) :=
    fun n k h => Nat.cast_choose ℚ h
  have e1 : p + q + 1 - p = q + 1 := by omega
  have e2 : p + q + 2 - (p + 2) = q := by omega
  have e3 : p + q + 3 - (p + 1) = q + 2 := by omega
  have e4 : p + q + 1 - (p + 1) = q := by omega
  have e5 : p + q + 2 - p = q + 2 := by omega
  have e6 : p + q + 3 - (p + 2) = q + 1 := by omega
  have f1 : (p + q + 3)! = (p + q + 3) * ((p + q + 2) * ((p + q + 1) !)) := by
    rw [show p + q + 3 = (p + q + 2) + 1 from rfl, Nat.factorial_succ,
      show p + q + 2 = (p + q + 1) + 1 from rfl, Nat.factorial_succ]
  have f2 : (p + q + 2)! = (p + q + 2) * ((p + q + 1) !) := by
    rw [show p + q + 2 = (p + q + 1) + 1 from rfl, Nat.factorial_succ]
  have f3 : (p + 2)! = (p + 2) * ((p + 1) * p !) := by
    rw [Nat.factorial_succ, Nat.factorial_succ]
  have f4 : (p + 1)! = (p + 1) * p ! := Nat.factorial_succ p
  have f5 : (q + 2)! = (q + 2) * ((q + 1) * q !) := by
    rw [Nat.factorial_succ, Nat.factorial_succ]
  have f6 : (q + 1)! = (q + 1) * q ! := Nat.factorial_succ q
  have P0 : (p ! : ℚ) ≠ 0 := by positivity
  have Q0 : (q ! : ℚ) ≠ 0 := by positivity
  have N0 : ((p + q + 1)! : ℚ) ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply @Nat.cast_injective ℚ <;> push_cast <;>
  rw [F _ _ (by omega)] <;> (try rw [F _ _ (by omega)]) <;>
  simp only [e1, e2, e3, e4, e5, e6, f1, f2, f3, f4, f5, f6] <;> push_cast <;>
  field_simp

private lemma gcd3_mul (m x y z : ℕ) :
    Nat.gcd (Nat.gcd (m * x) (m * y)) (m * z) = m * Nat.gcd (Nat.gcd x y) z := by
  rw [Nat.gcd_mul_left, Nat.gcd_mul_left]

theorem main : A.Statement := by
  intro n k hk hkn
  obtain ⟨p, rfl⟩ : ∃ p, k = p + 1 := ⟨k - 1, by omega⟩
  obtain ⟨q, rfl⟩ : ∃ q, n = p + q + 2 := ⟨n - (p + 2), by omega⟩
  have r1 : p + q + 2 - 1 = p + q + 1 := by omega
  have r2 : p + 1 - 1 = p := by omega
  have r3 : p + q + 2 + 1 = p + q + 3 := by omega
  rw [r1, r2, r3]
  obtain ⟨i1, i2, i3, i4, i5, i6⟩ := ids p q
  set m := (q + 2) * (p + q + 2) * (p + q + 3) with hm
  set Z := (p + q + 3).choose (p + 2)
  have mpos : 0 < m := by positivity
  have h := gcd3_eq (p + 1) (q + 1) (by omega) (by omega)
  have g1 := gcd3_mul m ((p + q + 1).choose p) ((p + q + 2).choose (p + 2))
    ((p + q + 3).choose (p + 1))
  have g2 := gcd3_mul m ((p + q + 1).choose (p + 1)) ((p + q + 2).choose p)
    ((p + q + 3).choose (p + 2))
  rw [i1, i2, i3] at g1
  rw [i4, i5, i6] at g2
  have g1' := gcd3_mul Z ((p + 1) * (p + 2) * (q + 2)) ((p + q + 2) * (q + 1) * (q + 2))
    ((p + q + 2) * (p + q + 3) * (p + 2))
  have g2' := gcd3_mul Z ((p + 2) * (q + 1) * (q + 2)) ((p + q + 2) * (p + 1) * (p + 2))
    ((p + q + 2) * (p + q + 3) * (q + 2))
  rw [g1'] at g1
  rw [g2'] at g2
  have h' : Nat.gcd (Nat.gcd ((p + 1) * (p + 2) * (q + 2)) ((p + q + 2) * (q + 1) * (q + 2)))
      ((p + q + 2) * (p + q + 3) * (p + 2)) =
      Nat.gcd (Nat.gcd ((p + 2) * (q + 1) * (q + 2)) ((p + q + 2) * (p + 1) * (p + 2)))
      ((p + q + 2) * (p + q + 3) * (q + 2)) := by
    have := h
    convert this using 3 <;> ring
  rw [h'] at g1
  have := g1.symm.trans g2
  exact Nat.eq_of_mul_eq_mul_left mpos this

end TuriMath.StarOfDavid
