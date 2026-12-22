module

public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

@[expose] public section
open Finset
namespace Korselt.Almost
set_option autoImplicit false

theorem extend_character {D G : Type} [AddCommGroup D] [AddCommGroup G]
    [Fintype D] [Fintype G] (i : D →+ G) (hi : Function.Injective i)
    (ψ : AddChar D ℂ) :
    ∃ χ : AddChar G ℂ, ∀ x : D, χ (i x) = ψ x := by
  classical
  by_contra miss
  have vanish (χ : AddChar G ℂ) :
      ∑ x : D, χ (i x) * ψ (-x) = 0 := by
    let ξ := χ.compAddMonoidHom i + ψ.compAddMonoidHom (-AddMonoidHom.id D)
    have hne : ξ ≠ 0 := by
      intro he
      apply miss
      refine ⟨χ,fun x => ?_⟩
      have hh := congrArg (fun f : AddChar D ℂ => f x) he
      change χ (i x) * ψ (-x) = 1 at hh
      calc
        χ (i x) = χ (i x) * ψ (-x) * ψ x := by
          rw [mul_assoc, ← ψ.map_add_eq_mul, neg_add_cancel,ψ.map_zero_eq_one,mul_one]
        _ = ψ x := by rw [hh,one_mul]
    exact show ∑ x, ξ x = 0 from AddChar.sum_eq_zero_iff_ne_zero.mpr hne
  have h : ∑ χ : AddChar G ℂ, ∑ x : D, χ (i x) * ψ (-x) = 0 :=
    sum_eq_zero fun χ _ => vanish χ
  rw [sum_comm] at h
  simp_rw [←sum_mul,AddChar.sum_apply_eq_ite,show ∀ x : D, i x = 0 ↔ x = 0 from
    fun x => ⟨fun he => hi (he.trans (map_zero i).symm),fun he => by rw [he,map_zero]⟩,
    ite_mul,zero_mul] at h
  simp [Fintype.card_ne_zero] at h

#print axioms extend_character
end Korselt.Almost
