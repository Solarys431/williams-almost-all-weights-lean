module

public import Shift

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Korselt.Analytic
open Complex MeasureTheory DirichletCharacter

/-- Uniform in the modulus, including imprimitive nonprincipal characters.
No logarithmic loss beyond the single factor log(2m). -/
theorem hypD_of_grh (grh : Ipotesi.GRH) : Ipotesi.HypD := by
  intro σ hσ hσ1
  obtain ⟨C,hC,h⟩ := maggiorante_verticale σ hσ
  have hk := stripFactor_pos hσ hσ1
  have hp : 0 < 1 / (2 * Real.pi) := by positivity
  refine ⟨(1 / (2 * Real.pi)) * stripFactor σ * C, by positivity, ?_⟩
  intro m hm χ hn x hx
  have hx0 : 0 < x := by linarith
  obtain ⟨hi, hbound⟩ := h m (NeZero.pos m)
  have hline : σ ∈ Set.Icc σ 2 := ⟨le_rfl, by linarith⟩
  have hle := integral_mono (weight_integrable grh hn hx0 hσ hσ1 hline).norm
    (hi.const_mul (stripFactor σ * x^σ)) (weight_bound grh hn hx0 hσ hσ1 hline)
  rw [integral_const_mul] at hle
  have hfin := (norm_integral_le_integral_norm _).trans (hle.trans
    (mul_le_mul_of_nonneg_left hbound (by positivity)))
  rw [← perron_character χ hx0, shift grh hn hx hσ hσ1, norm_smul, Real.norm_of_nonneg hp.le]
  exact (mul_le_mul_of_nonneg_left hfin hp.le).trans_eq (by ring)

#check hypD_of_grh
#print axioms hypD_of_grh
end Korselt.Analytic
