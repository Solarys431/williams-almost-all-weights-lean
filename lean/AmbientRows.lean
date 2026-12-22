module

public import CharTurns
public import RowCap

@[expose] public section
namespace Korselt.Almost
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
variable {m : ℕ} [NeZero m]
omit [NeZero m] in
def toDir (ψ : AddChar (Additive (ZMod m)ˣ) ℂ) : DirichletCharacter ℂ m :=
  MulChar.ofUnitHom (MonoidHom.toHomUnits
    (show (ZMod m)ˣ →* ℂ from
      { toFun := fun x => ψ (Additive.ofMul x)
        map_one' := ψ.map_zero_eq_one
        map_mul' := fun x y => ψ.map_add_eq_mul (Additive.ofMul x) (Additive.ofMul y) }))

omit [NeZero m] in
@[simp] theorem toDir_eval (ψ : AddChar (Additive (ZMod m)ˣ) ℂ) (x : (ZMod m)ˣ) :
    toDir ψ (x : ZMod m) = ψ (Additive.ofMul x) := by
  unfold toDir
  rw [MulChar.ofUnitHom_coe]
  rfl

omit [NeZero m] in
theorem toDir_injective :
    Function.Injective (toDir (m := m)) := by
  intro ψ φ he
  ext x
  have hh := congrArg (fun f : DirichletCharacter ℂ m => f (x.toMul : ZMod m)) he
  simp only [toDir_eval] at hh
  exact hh



abbrev Ambient (M : ℕ) := Additive (ZMod M)ˣ × ZMod 2

def leftChar (ψ : AddChar (Ambient m) ℂ) : AddChar (Additive (ZMod m)ˣ) ℂ :=
  ψ.compAddMonoidHom (AddMonoidHom.inl _ _)

def outer (ψ : AddChar (Ambient m) ℂ) := toDir (leftChar ψ)
def sgn (ψ : AddChar (Ambient m) ℂ) := (ψ (0,1)).re

omit [NeZero m] in
theorem sign_value (ψ : AddChar (Ambient m) ℂ) :
    (sgn ψ = 1 ∨ sgn ψ = -1) ∧ ((sgn ψ:ℝ):ℂ) = ψ (0,1) := by
  have hh : ψ (0,1)^2 = 1 := by
    rw [sq,←ψ.map_add_eq_mul, show ((0,1) : Ambient m)+(0,1) = 0 by
      ext <;> simp; decide,ψ.map_zero_eq_one]
  rcases sq_eq_one_iff.mp hh with h|h <;> simp [sgn,h]

omit [NeZero m] in
theorem outer_inj (ψ ψ' : AddChar (Ambient m) ℂ) (he : outer ψ = outer ψ')
    (hs : sgn ψ = sgn ψ') : ψ = ψ' := by
  have h := toDir_injective he
  have h1 : ψ (0,1) = ψ' (0,1) := by rw [←(sign_value ψ).2,←(sign_value ψ').2,hs]
  ext ⟨a,b⟩
  have H : ψ (a,0) = ψ' (a,0) := congrArg (fun g : AddChar (Additive (ZMod m)ˣ) ℂ => g a) h
  have hb : b = 0 ∨ b = 1 := by revert b; decide
  rcases hb with rfl|rfl
  · exact H
  · have hh : ((a,1) : Ambient m) = (a,0)+(0,1) := by simp
    rw [hh,ψ.map_add_eq_mul,ψ'.map_add_eq_mul,H,h1]

def labelAt (m p : ℕ) : Ambient m :=
  if h : IsUnit (p:ZMod m) then (Additive.ofMul h.unit,1) else 0

omit [NeZero m] in
theorem label_eval (ψ : AddChar (Ambient m) ℂ) {p : ℕ} (h : IsUnit (p:ZMod m)) :
    outer ψ p * (sgn ψ : ℂ) = ψ (labelAt m p) := by
  have H : outer ψ p = ψ (Additive.ofMul h.unit,0) := by
    exact (congrArg (fun x => outer ψ x) h.unit_spec.symm).trans (toDir_eval (leftChar ψ) h.unit)
  rw [H,(sign_value ψ).2,←ψ.map_add_eq_mul,labelAt,dite_eq_left h]
  simp

#print axioms outer_inj
#print axioms label_eval
end
end Korselt.Almost
