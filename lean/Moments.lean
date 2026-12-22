module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! A finite exceptional-set inequality. B is any periodic-model sum,
    A is the actual weighted count; no independence is assumed. -/
namespace Korselt.Almost
open Finset
noncomputable section
set_option autoImplicit false

theorem variance_bound {ι : Type*} (S : Finset ι) (B : ι → ℝ)
    (m u v : ℝ)
    (h1 : S.card * m - u ≤ ∑ a ∈ S, B a)
    (h2 : ∑ a ∈ S, B a ^ 2 ≤ S.card * m ^ 2 + v)
    (hm : 0 ≤ m) :
    ∑ a ∈ S, (B a - m)^2 ≤ v + 2*m*u := by
  have he : ∑ a ∈ S, (B a - m)^2 =
      (∑ a ∈ S, B a ^ 2) - 2*m * (∑ a ∈ S, B a) + S.card * m^2 := by
    simp_rw [show ∀ a, (B a - m)^2 = B a ^ 2 - 2*m*B a + m^2 by intro a; ring]
    rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  rw [he]
  linarith [mul_le_mul_of_nonneg_left h1 hm]

theorem exceptional_bound {ι : Type*} (S : Finset ι) (A B : ι → ℝ)
    {m u v w : ℝ} (hm : 0 < m)
    (h1 : S.card * m - u ≤ ∑ a ∈ S, B a)
    (h2 : ∑ a ∈ S, B a ^ 2 ≤ S.card * m ^ 2 + v)
    (h3 : ∑ a ∈ S, |A a - B a| ≤ w) :
    (((S.filter fun a => A a < m/2).card : ℝ) * m^2) ≤
      4*m*w + 16*(v + 2*m*u) := by
  have point (a : ι) :
      (if A a < m/2 then (1:ℝ) else 0) * m^2 ≤
        4*m*|A a - B a| + 16*(B a - m)^2 := by
    have hpos := mul_nonneg hm.le (abs_nonneg (A a - B a))
    split
    · by_cases hb : B a < 3*m/4
      · nlinarith [mul_nonneg (show 0 ≤ 3*m - 4*B a by linarith)
          (show 0 ≤ 5*m - 4*B a by linarith)]
      · have : m/4 ≤ |A a - B a| := by linarith [neg_le_abs (A a-B a)]
        nlinarith [mul_le_mul_of_nonneg_left this hm.le,sq_nonneg (B a-m)]
    · nlinarith [sq_nonneg (B a-m)]
  have he := sum_le_sum (s := S) (fun a _ => point a)
  rw [← sum_mul, sum_boole, sum_add_distrib, ← mul_sum, ← mul_sum] at he
  linarith [mul_le_mul_of_nonneg_left h3 hm.le, variance_bound S B m u v h1 h2 hm.le]

#print axioms exceptional_bound
end
end Korselt.Almost
