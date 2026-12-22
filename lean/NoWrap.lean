module

public import CubeLift

@[expose] public section
noncomputable section
namespace Korselt.Almost
open Finset
open scoped Classical
set_option autoImplicit false
namespace Window

variable {q l n : ℕ} [NeZero q]
def inside (l n : ℕ) (p : Quad ℤ) := ∀ j, (l:ℤ) < points p j ∧ points p j ≤ n
def ok (l n : ℕ) (p : Quad (ZMod q)) := ∀ j, l < (points p j).val ∧ (points p j).val ≤ n

theorem lifted_points (hq : 2*n < q) (p : Quad (ZMod q)) (hp : ok l n p) (j : V) :
    points (liftQ p) j = ((points p j).val:ℤ) := by
  obtain ⟨t,u,v,x⟩ := p
  have b0 : (x).val ≤ n := (hp (false,false,false)).2
  have b1 : (x+t).val ≤ n := (hp (true,false,false)).2
  have b2 : (x+u).val ≤ n := (hp (false,true,false)).2
  have b3 : (x+v).val ≤ n := (hp (false,false,true)).2
  have b4 : (x+u+t).val ≤ n := (hp (true,true,false)).2
  have b5 : (x+v+t).val ≤ n := (hp (true,false,true)).2
  have b6 : (x+v+u).val ≤ n := (hp (false,true,true)).2
  have b7 : (x+v+u+t).val ≤ n := (hp (true,true,true)).2
  have e0 := val_relation (A:=x) (B:=x+u+t) (C:=x+t) (D:=x+u)
    (by abel) (by omega) (by omega)
  have e1 := val_relation (A:=x) (B:=x+v+t) (C:=x+t) (D:=x+v)
    (by abel) (by omega) (by omega)
  have e2 := val_relation (A:=x) (B:=x+v+u) (C:=x+u) (D:=x+v)
    (by abel) (by omega) (by omega)
  have e3 := val_relation (A:=x+v) (B:=x+v+u+t) (C:=x+v+t) (D:=x+v+u)
    (by abel) (by omega) (by omega)
  obtain ⟨i,j,k⟩ := j
  cases i <;> cases j <;> cases k <;> simp only [points,corners,liftQ] <;> omega

theorem to_inside (hq : 2*n < q) (p : Quad (ZMod q)) (hp : ok l n p) :
    inside l n (liftQ p) := by
  intro j
  rw [lifted_points hq p hp j]
  exact_mod_cast hp j

omit [NeZero q] in
theorem to_ok (hq : 2*n < q) (p : Quad ℤ) (hp : inside l n p) : ok l n (castQ q p) := by
  intro j
  have H := hp j
  have hv : ((points (castQ q p) j).val:ℤ) = points p j := by
    rw [cast_points,cast_val _ (by omega) (by omega)]
  omega

theorem lift_cast (hq : 2*n < q) (p : Quad ℤ) (hp : inside l n p) :
    liftQ (castQ q p) = p := by
  have eq (j : V) : points (liftQ (castQ q p)) j = points p j := by
    have H := hp j
    rw [lifted_points hq _ (to_ok hq p hp),cast_points,cast_val _ (by omega) (by omega)]
  generalize liftQ (castQ q p) = r at *
  obtain ⟨t,u,v,x⟩ := p
  obtain ⟨a,b,c,y⟩ := r
  have h0 : y = x := eq (false,false,false)
  have h1 : y+a = x+t := eq (true,false,false)
  have h2 : y+b = x+u := eq (false,true,false)
  have h3 : y+c = x+v := eq (false,false,true)
  simp only [Prod.mk.injEq]
  omega

#print axioms lifted_points
#print axioms lift_cast
end Window
end Korselt.Almost
