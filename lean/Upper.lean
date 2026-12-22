module

public import Continuation

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Korselt.Analytic
open DirichletCharacter Complex Filter Set MeasureTheory
variable {m : ℕ} [NeZero m] {χ : DirichletCharacter ℂ m}

theorem L_upper (hn : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    ‖LFunction χ s‖ ≤ ‖s‖ * ((m:ℝ) / s.re) := by
  rw [integral_extended hn hs, norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have he : -(s.re+1) < -1 := by linarith
  have hh : IntegrableOn (fun t : ℝ => (m:ℝ) * t ^ (-(s.re+1))) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt he zero_lt_one).const_mul _
  refine (norm_integral_le_of_norm_le hh ?_).trans ?_
  · filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (1:ℝ)))] with t ht
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans ht),
      neg_re, add_re, one_re]
    exact mul_le_mul_of_nonneg_right (partial_icc hn ⌊t⌋₊)
      (Real.rpow_nonneg (zero_lt_one.trans ht).le _)
  · rw [integral_const_mul, integral_Ioi_rpow_of_lt he zero_lt_one,
      Real.one_rpow, show -(s.re+1)+1 = -s.re by ring]
    exact le_of_eq (by ring)

#print axioms L_upper
end Korselt.Analytic
