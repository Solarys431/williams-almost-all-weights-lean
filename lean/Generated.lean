module

public import TurnLoss

@[expose] public section
open Finset
noncomputable section
namespace Korselt.Almost
open Sottogruppi
open scoped Classical
set_option autoImplicit false
variable {m : ℕ} [NeZero m]

def subgroupAt (m : ℕ) (T : Finset ℕ) : AddSubgroup (Ambient m) :=
  AddSubgroup.closure ((labelAt m) '' (T : Set ℕ))

def generatedAt (m : ℕ) (T : Finset ℕ) (i : ↥T) : subgroupAt m T :=
  ⟨labelAt m i.val,AddSubgroup.subset_closure ⟨i.val,i.property,rfl⟩⟩

theorem nontrivial_lift {T : Finset ℕ} (ψ : AddChar (subgroupAt m T) ℂ) (hne : ψ ≠ 0) :
    ∃ χ : AddChar (Ambient m) ℂ, χ ∉ ann (phaseMap m) T ∧
      ∀ i : ↥T, χ (labelAt m i.val) = ψ (generatedAt m T i) := by
  obtain ⟨χ,hχ⟩ := extend_character (subgroupAt m T).subtype Subtype.val_injective ψ
  refine ⟨χ,?_,fun i => hχ (generatedAt m T i)⟩
  intro ha
  have hz : subgroupAt m T ≤ χ.toAddMonoidHom.ker := by
    unfold subgroupAt
    rw [AddSubgroup.closure_le]
    rintro _ ⟨p,hp,rfl⟩
    have H : turn (labelAt m p) χ = 0 := (mem_ann _).mp ha p hp
    have he := turn_circle (labelAt m p) χ
    rw [H,AddCircle.toCircle_zero] at he
    change χ (labelAt m p) = (1:ℂ)
    exact congrArg (fun y : Circle => (y:ℂ)) he.symm
  apply hne
  ext x
  rw [← hχ x]
  exact hz x.property

#print axioms nontrivial_lift
end Korselt.Almost
