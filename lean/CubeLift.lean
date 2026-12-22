module

public import CubeVertices

@[expose] public section
noncomputable section
namespace Korselt.Almost
open Finset
open scoped Classical
set_option autoImplicit false
namespace Window

variable {q : ℕ} [NeZero q]
def liftQ (p : Quad (ZMod q)) : Quad ℤ :=
  let (t,u,v,x) := p
  (((x+t).val:ℤ)-x.val, ((x+u).val:ℤ)-x.val, ((x+v).val:ℤ)-x.val, x.val)

def castQ (q : ℕ) (p : Quad ℤ) : Quad (ZMod q) :=
  let (t,u,v,x) := p
  (t,u,v,x)

theorem cast_lift (p : Quad (ZMod q)) : castQ q (liftQ p) = p := by
  obtain ⟨t,u,v,x⟩ := p
  simp [castQ, liftQ]

omit [NeZero q] in
theorem cast_points (p : Quad ℤ) (i : V) :
    points (castQ q p) i = ((points p i : ℤ) : ZMod q) := by
  obtain ⟨t,u,v,x⟩ := p
  obtain ⟨i,j,k⟩ := i
  cases i <;> cases j <;> cases k <;> simp [points, corners, castQ]

omit [NeZero q] in
theorem cast_val (x : ℤ) (hl : 0 ≤ x) (hu : x < q) :
    ((x:ZMod q).val:ℤ) = x := by
  lift x to ℕ using hl
  rw [Int.cast_natCast, ZMod.val_natCast_of_lt (by omega)]

theorem val_relation {A B C D : ZMod q} (h : A+B=C+D) (hab : A.val + B.val < q)
    (hcd : C.val + D.val < q) : (A.val:ℤ)+B.val = C.val+D.val := by
  have e : ((A.val + B.val:ℕ) : ZMod q) = ((C.val + D.val:ℕ) : ZMod q) := by
    simpa using h
  have he := congrArg ZMod.val e
  rw [ZMod.val_natCast_of_lt hab,ZMod.val_natCast_of_lt hcd] at he
  omega
#print axioms val_relation
end Window
end Korselt.Almost
