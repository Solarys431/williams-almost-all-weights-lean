module

public import Weight

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Korselt.Analytic
open Complex MeasureTheory DirichletCharacter Filter
open scoped Topology

theorem shift {m : ℕ} [NeZero m] {χ : DirichletCharacter ℂ m}
    (grh : Ipotesi.GRH) (hn : χ ≠ 1) {x : ℝ} (hx : 1 ≤ x)
    {σ : ℝ} (hσ : 1/2 < σ) (hσ1 : σ < 1) :
    (∫ t : ℝ, meromorphicWeight χ x (line 2 t)) =
      ∫ t : ℝ, meromorphicWeight χ x (line σ t) := by
  have hs : σ ≤ 2 := by linarith
  have hx0 : 0 < x := by linarith
  have hk := stripFactor_pos hσ hσ1
  let B := fun T : ℝ => (stripFactor σ * x^(2:ℝ)) *
    (72 * Real.log (2 * (m:ℝ)) * (1 + T) ^ (-(3/2:ℝ)))
  have hb : Tendsto B atTop (𝓝 0) := by
    have h1 : Tendsto (fun T : ℝ => 1 + T) atTop atTop :=
      tendsto_atTop_mono (fun T => by dsimp; linarith) tendsto_id
    have h2 := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 3/2)).comp h1
    simpa only [B, Function.comp_def, mul_zero] using
      (h2.const_mul (72 * Real.log (2 * (m:ℝ)))).const_mul (stripFactor σ * x^(2:ℝ))
  refine move_line hs ((weight_holo grh hn hx0).mono ?_)
    (weight_integrable grh hn hx0 hσ hσ1 ⟨le_rfl,hs⟩)
    (weight_integrable grh hn hx0 hσ hσ1 ⟨hs,le_rfl⟩) hb ?_
  · intro z hz
    exact hσ.trans_le hz.1
  · intro u hu t
    have hg := maggiorante_puntuale u (hσ.trans_le hu.1) m (NeZero.pos m) t
    have hp : (1:ℝ) ≤ m := by exact_mod_cast NeZero.pos m
    have hg0 : 0 ≤ Real.log (8 * (m:ℝ) * (4 + |t|)) :=
      Real.log_nonneg (by nlinarith [abs_nonneg t])
    refine (weight_bound grh hn hx0 hσ hσ1 hu t).trans ?_
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx hu.2) hk.le)
      hg (div_nonneg hg0 (by positivity)) (by positivity)

#print axioms shift
end Korselt.Analytic
