module

public import ExtendCharacters
public import PotaturaSottogruppi

@[expose] public section
open Finset Real
noncomputable section
namespace Korselt.Almost
open Sottogruppi
set_option autoImplicit false
variable {G : Type} [AddCommGroup G] [Fintype G]

def circleVal (a : G) (ψ : AddChar G ℂ) : Circle :=
  ⟨ψ a,mem_sphere_zero_iff_norm.mpr (ψ.norm_apply a)⟩

def turn (a : G) (ψ : AddChar G ℂ) : Cerchio :=
  (AddCircle.homeomorphCircle (one_ne_zero : (1:ℝ) ≠ 0)).symm (circleVal a ψ)

theorem turn_circle (a : G) (ψ : AddChar G ℂ) :
    AddCircle.toCircle (turn a ψ) = circleVal a ψ := by
  rw [← AddCircle.homeomorphCircle_apply (one_ne_zero : (1:ℝ) ≠ 0)]
  exact Homeomorph.apply_symm_apply _ _

def turnHom (a : G) : AddChar G ℂ →+ Cerchio where
  toFun := turn a
  map_zero' := by
    apply AddCircle.injective_toCircle one_ne_zero
    rw [turn_circle, AddCircle.toCircle_zero]
    ext : 1
    rfl
  map_add' := by
    intro x y
    apply AddCircle.injective_toCircle one_ne_zero
    rw [AddCircle.toCircle_add,turn_circle,turn_circle,turn_circle]
    ext : 1
    rfl

theorem real_phase (a : G) (ψ : AddChar G ℂ) :
    ∃ t : ℝ, ψ a = Complex.exp (↑(2 * π * t) * Complex.I) ∧
      |t - round t| = ‖turnHom a ψ‖ := by
  obtain ⟨t,he,_⟩ := rappresentante (turn a ψ)
  refine ⟨t,?_,?_⟩
  · have hh := turn_circle a ψ
    rw [← he,AddCircle.toCircle_apply_mk,div_one] at hh
    exact congrArg (fun z : Circle => (z:ℂ)) hh.symm
  · change _ = ‖turn a ψ‖
    rw [← he,UnitAddCircle.norm_eq]

#print axioms real_phase
end Korselt.Almost
