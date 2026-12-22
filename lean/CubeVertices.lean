module

public import ShiftMean
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Prod

@[expose] public section
noncomputable section
namespace Korselt.Almost
open Finset
open scoped Classical
set_option autoImplicit false
namespace Window

/-- Base and three adjacent vertices, in the order of the iterated differences. -/
abbrev Quad (α : Type) := α × α × α × α
abbrev V := Bool × Bool × Bool

def corners {α : Type} (x a b c d e f g : α) : V → α
  | (false,false,false) => x
  | (true,false,false) => a
  | (false,true,false) => b
  | (true,true,false) => d
  | (false,false,true) => c
  | (true,false,true) => e
  | (false,true,true) => f
  | (true,true,true) => g

theorem product8 (x a b c d e f g : ℝ) :
    ∏ j : V, corners x a b c d e f g j =
      ((x*a)*(b*d))*((c*e)*(f*g)) := by
  simp only [Fintype.prod_prod_type, Fintype.prod_bool, corners]
  ring

def points {G : Type} [AddCommGroup G] (p : Quad G) : V → G :=
  let (t,u,v,x) := p
  corners x (x+t) (x+u) (x+v) (x+u+t) (x+v+t) (x+v+u) (x+v+u+t)

theorem product_points {G : Type} [AddCommGroup G] (f : G → ℝ) (t u v x : G) :
    ∏ j, f (points (t,u,v,x) j) = delta (delta (delta f t) u) v x := by
  have he : (fun j => f (points (t,u,v,x) j)) =
      corners (f x) (f (x+t)) (f (x+u)) (f (x+v))
        (f (x+u+t)) (f (x+v+t)) (f (x+v+u)) (f (x+v+u+t)) := by
    funext ⟨i,j,k⟩
    cases i <;> cases j <;> cases k <;> rfl
  change (∏ j, (fun i => f (points (t,u,v,x) i)) j) = _
  rw [he, product8]
  rfl

theorem raw_sum {q : ℕ} [NeZero q] (f : ZMod q → ℝ) :
    cubeMean f = (∑ p : Quad (ZMod q), ∏ j, f (points p j)) / (q:ℝ)^4 := by
  simp only [cubeMean,av,Fintype.sum_prod_type,product_points,ZMod.card, div_eq_mul_inv, ← sum_mul]
  ring

#print axioms raw_sum
end Window
end Korselt.Almost
