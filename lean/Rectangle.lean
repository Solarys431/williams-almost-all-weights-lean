module

public import LogBox

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Korselt.Analytic
open Complex Filter MeasureTheory
open scoped Topology

/-- Contour shift with an explicit uniform bound on the two horizontal edges. -/
theorem move_line {σ : ℝ} (hs : σ ≤ 2) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f {z | z.re ∈ Set.Icc σ 2})
    (hl : Integrable fun t => f (line σ t)) (hr : Integrable fun t => f (line 2 t))
    {B : ℝ → ℝ} (hB : Tendsto B atTop (𝓝 0))
    (hbound : ∀ u ∈ Set.Icc σ 2, ∀ t : ℝ, ‖f (line u t)‖ ≤ B |t|) :
    (∫ t : ℝ, f (line 2 t)) = ∫ t : ℝ, f (line σ t) := by
  let H := fun t : ℝ => ∫ u : ℝ in σ..2, f (line u t)
  let V := fun u T : ℝ => ∫ t : ℝ in -T..T, f (line u t)
  have rect (T : ℝ) : H (-T) - H T + I * V 2 T - I * V σ T = 0 := by
    have d := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
      ⟨σ,-T⟩ ⟨2,T⟩ (hf.mono (by
        intro z hz
        change z.re ∈ Set.Icc σ 2
        have h : z.re ∈ Set.uIcc σ 2 := hz.1
        rwa [Set.uIcc_of_le hs] at h))
    simpa only [smul_eq_mul, H, V, line] using d
  have hor (g : ℝ → ℝ) (hg : ∀ t, |g t| = |t|) :
      Tendsto (fun T => H (g T)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun T => B T * |2-σ|) ?_
      (by simpa only [zero_mul] using hB.mul_const |2-σ|)
    filter_upwards [eventually_ge_atTop (0:ℝ)] with T ht
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    have hu := Set.uIoc_subset_uIcc hx
    rw [Set.uIcc_of_le hs] at hu
    simpa only [hg, abs_of_nonneg ht] using hbound x hu (g T)
  have hm := hor Neg.neg abs_neg
  have hp := hor id (fun _ => rfl)
  have vl : Tendsto (V σ) atTop (𝓝 (∫ t, f (line σ t))) :=
    intervalIntegral_tendsto_integral hl tendsto_neg_atTop_atBot tendsto_id
  have vr : Tendsto (V 2) atTop (𝓝 (∫ t, f (line 2 t))) :=
    intervalIntegral_tendsto_integral hr tendsto_neg_atTop_atBot tendsto_id
  have hz := tendsto_nhds_unique (((hm.sub hp).add (vr.const_mul I)).sub (vl.const_mul I))
    ((tendsto_const_nhds (x := (0:ℂ))).congr (fun T => (rect T).symm))
  apply mul_left_cancel₀ Complex.I_ne_zero
  apply sub_eq_zero.mp
  simpa only [sub_self, zero_add] using hz

#print axioms move_line
end Korselt.Analytic
