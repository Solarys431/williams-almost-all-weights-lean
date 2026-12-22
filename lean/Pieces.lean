module

public import LogBox

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Korselt.Analytic
open Complex MeasureTheory

theorem pow_ratio {v x : ℝ} (hv : 0 < v) (hx : 0 < x) (s : ℂ) :
    ((v / x : ℝ) : ℂ) ^ (-s) = (x:ℂ)^s / (v:ℂ)^s := by
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr (div_pos hv hx).ne'),
    cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx.ne'),
    cpow_def_of_ne_zero (ofReal_ne_zero.mpr hv.ne'), ← exp_sub,
    ← ofReal_log (div_pos hv hx).le, ← ofReal_log hv.le, ← ofReal_log hx.le,
    Real.log_div hv.ne' hx.ne', ofReal_sub]
  congr 1
  ring

def piece (f : ℕ → ℂ) (x : ℝ) (n : ℕ) (t : ℝ) : ℂ :=
  LSeries.term f (line 2 t) n * (x:ℂ) ^ (line 2 t) / (line 2 t) ^ 2

theorem piece_eq (f : ℕ → ℂ) {x : ℝ} (hx : 0 < x) {n : ℕ} (hn : 0 < n) (t : ℝ) :
    piece f x n t = f n * ((((n:ℝ) / x : ℝ) : ℂ) ^ (-line 2 t) / (line 2 t)^2) := by
  rw [piece, LSeries.term_of_ne_zero hn.ne', pow_ratio (by positivity) hx, ofReal_natCast]
  simp only [div_eq_mul_inv]
  ring

theorem piece_integral (f : ℕ → ℂ) {x : ℝ} (hx : 0 < x) {n : ℕ} (hn : 0 < n) :
    (1 / (2 * Real.pi)) • (∫ t : ℝ, piece f x n t) =
       f n * ((max 0 (Real.log (x / n)) : ℝ) : ℂ) := by
  have hn' : 0 < (n:ℝ) := by positivity
  simp_rw [piece_eq f hx hn]
  rw [integral_const_mul, ← mul_smul_comm, perron_kernel (div_pos hn' hx),
    Real.log_div hn'.ne' hx.ne', neg_sub, ← Real.log_div hx.ne' hn'.ne']

theorem piece_norm (f : ℕ → ℂ) {x : ℝ} (hx : 0 < x) (n : ℕ) (t : ℝ) :
    ‖piece f x n t‖ = (‖LSeries.term f 2 n‖ * x^2) * ‖((line 2 t)^2)⁻¹‖ := by
  rw [piece, norm_div, norm_mul, norm_inv, div_eq_mul_inv, norm_cpow_eq_rpow_re_of_pos hx,
    line_re, Real.rpow_two, LSeries.norm_term_eq, LSeries.norm_term_eq, line_re]
  norm_num

theorem piece_integrable (f : ℕ → ℂ) {x : ℝ} (hx : 0 < x) (n : ℕ) :
    Integrable (piece f x n) := by
  have hc : Continuous (piece f x n) := by
    rcases n.eq_zero_or_pos with h | h
    · rw [h, show piece f x 0 = (fun _ => 0) by ext; simp [piece]]
      exact continuous_const
    simp_rw [funext (piece_eq f hx h)]
    have hl : Continuous (line 2) := by unfold line; fun_prop
    exact continuous_const.mul ((hl.neg.const_cpow (Or.inl (ofReal_ne_zero.mpr
      (div_pos (by positivity) hx).ne'))).div (hl.pow 2)
        fun t => pow_ne_zero _ (line_nz (by norm_num) t))
  refine (integrable_line_two.norm.const_mul (‖LSeries.term f 2 n‖ * x^2)).mono'
    hc.aestronglyMeasurable (ae_of_all _ fun t => ?_)
  exact (piece_norm f hx n t).le

theorem piece_summable {f : ℕ → ℂ} (hf : LSeriesSummable f 2)
    {x : ℝ} (hx : 0 < x) :
    Summable (fun n => ∫ t : ℝ, ‖piece f x n t‖) := by
  simp_rw [piece_norm f hx, integral_const_mul]
  have h : Summable (LSeries.term f 2) := hf
  exact (h.norm.mul_right _).mul_right _

#print axioms piece_integral
#print axioms piece_summable
#print axioms piece_integrable
end Korselt.Analytic
