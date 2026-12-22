module

public import ChoosePruned

@[expose] public section
noncomputable section
namespace Korselt.Almost
open Sottogruppi Finset Real
open scoped Classical
set_option autoImplicit false

theorem turn_loss {G : Type} [AddCommGroup G] [Fintype G] (a : G) (ψ : AddChar G ℂ) :
    8 * ‖turnHom a ψ‖ ^ 2 ≤ 1 - (ψ a).re := by
  obtain ⟨t,he,hn⟩ := rappresentante (turn a ψ)
  have hh := turn_circle a ψ
  rw [← he, AddCircle.toCircle_apply_mk,div_one] at hh
  have heq : ψ a = Complex.exp (↑(2*π*t) * Complex.I) :=
    congrArg (fun z : Circle => (z:ℂ)) hh.symm
  have hh' : |t| ≤ 1/2 := by
    rw [← hn,← he,UnitAddCircle.norm_eq]
    exact abs_sub_round t
  have hc : |2*π*t| ≤ π := by
    rw [abs_mul,abs_of_pos (by positivity : 0 < 2*π)]
    nlinarith [Real.pi_pos]
  have h := Real.cos_le_one_sub_mul_cos_sq hc
  change 8 * ‖turn a ψ‖ ^ 2 ≤ _
  rw [heq,Complex.exp_ofReal_mul_I_re,hn,sq_abs]
  rw [show 2 / π^2 * (2*π*t)^2 = 8 * t^2 by field_simp; ring] at h
  linarith

theorem sum_loss {m : ℕ} [NeZero m] (T : Finset ℕ) (ψ : AddChar (Ambient m) ℂ)
    {d : ℝ} (hd : 0 ≤ d)
    (ht : d * T.card < Sottogruppi.dist (phaseMap m) T ψ) :
    8 * d^2 * T.card ≤ ∑ p ∈ T, (1 - (ψ (labelAt m p)).re) := by
  let f (p : ℕ) := ‖turnHom (labelAt m p) ψ‖
  change d * T.card < ∑ p ∈ T, f p at ht
  have hh := sum_mul_sq_le_sq_mul_sq T (fun _ => (1:ℝ)) f
  simp only [one_pow,one_mul,sum_const,nsmul_eq_mul,mul_one] at hh
  have h := (pow_lt_pow_left₀ ht (by positivity) (show (2:ℕ) ≠ 0 by decide)).trans_le hh
  have hc : 0 < (T.card:ℝ) := by
    by_contra! h0
    have hz : T.card = 0 := by exact_mod_cast (show (T.card:ℝ) = 0 by linarith [Nat.cast_nonneg (α:=ℝ) T.card])
    simp [card_eq_zero.mp hz] at ht
  have hl : d^2 * T.card < ∑ p ∈ T, f p ^ 2 := by
    apply lt_of_mul_lt_mul_left _ hc.le
    linarith only [h]
  have hs : ∑ p ∈ T, 8 * f p ^ 2 ≤ ∑ p ∈ T, (1 - (ψ (labelAt m p)).re) :=
    sum_le_sum fun p _ => turn_loss _ _
  rw [←mul_sum] at hs
  linarith only [hl,hs]

#print axioms sum_loss
#print axioms turn_loss
end Korselt.Almost
