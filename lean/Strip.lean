module

public import Upper

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Korselt.Analytic
open DirichletCharacter Complex Metric Set

/-- Explicit coefficient of the logarithmic bound on the strip. -/
def stripFactor (σ : ℝ) : ℝ :=
  let η := (σ - 1/2)/4
  let r := 2 - σ + 2*η
  2 * r / η / η

theorem strip {m : ℕ} [NeZero m] {χ : DirichletCharacter ℂ m}
    (grh : Ipotesi.GRH) (hn : χ ≠ 1) {σ : ℝ} (hσ : 1/2 < σ) (hσ1 : σ < 1)
    {z : ℂ} (lo : σ ≤ z.re) (hi : z.re ≤ 2) :
    ‖deriv (LFunction χ) z / LFunction χ z‖ ≤
      stripFactor σ * Real.log (8 * m * (4 + |z.im|)) := by
  let η := (σ - 1/2)/4
  let r := 2 - σ + 2*η
  let R := r + η
  let s : ℂ := 2 + (z.im:ℂ) * I
  let M := Real.log (8 * m * (4 + |z.im|))
  have hs : s.re = 2 := by simp [s]
  have hη : 0 < η := by unfold η; linarith
  have hR : R < 2 := by unfold R r η; linarith
  have hr : r < R := by unfold R; linarith
  have hw : ‖z-s‖ + η ≤ r := by
    have e : z-s = ((z.re - 2 : ℝ) : ℂ) := by apply Complex.ext <;> simp [s]
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith : z.re - 2 ≤ 0)]
    unfold r
    linarith
  have hm : (1:ℝ) ≤ m := by exact_mod_cast NeZero.pos m
  have hM : 0 < M := Real.log_pos (by nlinarith [abs_nonneg z.im])
  have U (w : ℂ) (h : w ∈ ball (0:ℂ) R) : s + w ∈ rightHalf := by
    change 1/2 < (s+w).re
    rw [add_re, hs]
    have hn' := (abs_re_le_norm w).trans_lt (mem_ball_zero_iff.mp h)
    unfold R r η at hn'
    linarith [(abs_lt.mp hn').1]
  have bound (w : ℂ) (h : w ∈ ball (0:ℂ) R) :
      ‖LFunction χ (s + w)‖ ≤ Real.exp M * ‖LFunction χ s‖ := by
    have hu : 1/2 < (s+w).re := U w h
    have hsw : ‖s+w‖ ≤ 4 + |z.im| := by
      have hh := norm_add_le (2:ℂ) ((z.im:ℂ)*I)
      rw [norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, norm_ofNat] at hh
      change ‖s‖ ≤ 2 + |z.im| at hh
      linarith [norm_add_le s w, mem_ball_zero_iff.mp h]
    have hdiv : (m:ℝ) / (s+w).re ≤ 2*m := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have ht := line_two_lower χ hs
    have hm' : Real.exp M = 8*m*(4+|z.im|) := Real.exp_log (by positivity)
    rw [hm']
    refine (L_upper hn (by linarith : 0 < (s+w).re)).trans ?_
    have hf := mul_le_mul hsw hdiv (div_nonneg (by positivity) (by linarith)) (by positivity)
    have hg := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 8*(m:ℝ)*(4+|z.im|))
    linarith
  have H := L_disk grh hn hM hη hw hr U bound
  rw [add_sub_cancel, show R-r = η by unfold R; ring] at H
  refine H.trans_eq ?_
  change 2*M*r/η/η = 2*r/η/η*M
  ring

#print axioms strip
#check strip
end Korselt.Analytic
