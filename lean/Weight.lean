module

public import Perron
public import Rectangle
public import Korselt.MaggioranteVerticale

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace Korselt.Analytic
open Complex MeasureTheory DirichletCharacter Filter
open scoped Topology

theorem stripFactor_pos {σ : ℝ} (hσ : 1/2 < σ) (hσ1 : σ < 1) :
    0 < stripFactor σ := by
  have he : 0 < (σ - 1/2)/4 := by linarith
  have hr : 0 < 2 - σ + 2 * ((σ - 1/2)/4) := by linarith
  unfold stripFactor
  dsimp only
  positivity

variable {m : ℕ} [NeZero m] {χ : DirichletCharacter ℂ m}
  {x σ : ℝ}

theorem weight_holo (grh : Ipotesi.GRH) (hn : χ ≠ 1) (hx : 0 < x) :
    DifferentiableOn ℂ (meromorphicWeight χ x) rightHalf := by
  have cp : Differentiable ℂ (fun s : ℂ => (x:ℂ)^s) :=
    differentiable_id.const_cpow (Or.inl (ofReal_ne_zero.mpr hx.ne'))
  refine ((holomorphic_quotient grh hn).mul cp.differentiableOn).div
    (differentiable_id.pow 2).differentiableOn ?_
  intro z hz
  change 1/2 < z.re at hz
  exact pow_ne_zero 2 (show z ≠ 0 by intro h; rw [h, zero_re] at hz; norm_num at hz)

theorem weight_bound (grh : Ipotesi.GRH) (hn : χ ≠ 1) (hx : 0 < x)
    (hσ : 1/2 < σ) (hσ1 : σ < 1) {u : ℝ} (hu : u ∈ Set.Icc σ 2) (t : ℝ) :
    ‖meromorphicWeight χ x (line u t)‖ ≤ (stripFactor σ * x^u) *
      (Real.log (8 * (m:ℝ) * (4 + |t|)) / (u^2 + t^2)) := by
  have h := strip grh hn hσ hσ1 (z := line u t)
    (by rw [line_re]; exact hu.1) (by rw [line_re]; exact hu.2)
  rw [line_im] at h
  rw [meromorphicWeight, neg_div, norm_div, norm_mul, norm_neg, norm_pow,
    norm_line_sq, norm_cpow_eq_rpow_re_of_pos hx, line_re]
  refine (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hx.le u)) (by positivity)).trans_eq ?_
  ring

theorem weight_cont (grh : Ipotesi.GRH) (hn : χ ≠ 1) (hx : 0 < x)
    {u : ℝ} (hu : 1/2 < u) : Continuous (fun t => meromorphicWeight χ x (line u t)) := by
  have hc : Continuous (line u) := by unfold line; fun_prop
  refine continuous_iff_continuousAt.mpr fun t => ?_
  have hmem : line u t ∈ rightHalf := by change 1/2 < (line u t).re; rwa [line_re]
  exact ((weight_holo grh hn hx).continuousOn.continuousAt
    (right_open.mem_nhds hmem)).comp hc.continuousAt

theorem weight_integrable (grh : Ipotesi.GRH) (hn : χ ≠ 1) (hx : 0 < x)
    (hσ : 1/2 < σ) (hσ1 : σ < 1) {u : ℝ} (hu : u ∈ Set.Icc σ 2) :
    Integrable fun t => meromorphicWeight χ x (line u t) := by
  have hu' := hσ.trans_le hu.1
  obtain ⟨_,_,h⟩ := maggiorante_verticale u hu'
  refine ((h m (NeZero.pos m)).1.const_mul (stripFactor σ * x^u)).mono'
    (weight_cont grh hn hx hu').aestronglyMeasurable
    (ae_of_all _ (weight_bound grh hn hx hσ hσ1 hu))

#print axioms weight_holo
#print axioms weight_bound
#print axioms weight_integrable
end Korselt.Analytic
