module

public import NoWrap
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Finset.Prod

@[expose] public section
noncomputable section
namespace Korselt.Almost
open Finset
open scoped Classical
set_option autoImplicit false
namespace Window

variable {q l n : ℕ} [NeZero q]
def window (l n : ℕ) : Finset (Quad ℤ) :=
  let B := Icc (-(n:ℤ)) (n:ℤ)
  (B ×ˢ B ×ˢ B ×ˢ B).filter (inside l n)

@[simp] theorem in_window {p : Quad ℤ} : p ∈ window l n ↔ inside l n p := by
  refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨?_,h⟩⟩
  obtain ⟨t,u,v,x⟩ := p
  have h0 : (l:ℤ) < x ∧ x ≤ n := h (false,false,false)
  have h1 : (l:ℤ) < x+t ∧ x+t ≤ n := h (true,false,false)
  have h2 : (l:ℤ) < x+u ∧ x+u ≤ n := h (false,true,false)
  have h3 : (l:ℤ) < x+v ∧ x+v ≤ n := h (false,false,true)
  simp only [mem_product,mem_Icc]
  omega

def raw (l n : ℕ) (f : ℕ → ℝ) :=
  ∑ p ∈ window l n, ∏ i, f (points p i).toNat

def clip (l n q : ℕ) (f : ℕ → ℝ) (x : ZMod q) :=
  if l < x.val ∧ x.val ≤ n then f x.val else 0

theorem cube_clip (hq : 2*n < q) (l : ℕ) (f : ℕ → ℝ) :
    cubeMean (clip l n q f) = raw l n f / (q:ℝ)^4 := by
  rw [raw_sum,raw]
  congr 1
  let S := (univ : Finset (Quad (ZMod q))).filter (ok l n)
  refine Eq.trans (sum_subset (show S ⊆ univ from subset_univ _) ?_).symm ?_
  · intro p _ hp
    have hn : ¬ ok l n p := fun h => hp (mem_filter.mpr ⟨mem_univ _,h⟩)
    unfold ok at hn
    obtain ⟨i,hi⟩ := not_forall.mp hn
    exact prod_eq_zero (mem_univ i) (by simp [clip,hi])
  · refine sum_bij' (fun p _ => liftQ p) (fun p _ => castQ q p)
      (fun p hp => in_window.mpr (to_inside hq p (mem_filter.mp hp).2))
      (fun p hp => mem_filter.mpr ⟨mem_univ _, to_ok hq p (in_window.mp hp)⟩)
      (fun p _ => cast_lift p)
      (fun p hp => lift_cast hq p (in_window.mp hp)) ?_
    intro p hp
    have hh := (mem_filter.mp hp).2
    exact prod_congr rfl fun i _ => by
      rw [lifted_points hq p hh i,Int.toNat_natCast,clip,ite_eq_left (hh i)]
#print axioms cube_clip
end Window
end Korselt.Almost
