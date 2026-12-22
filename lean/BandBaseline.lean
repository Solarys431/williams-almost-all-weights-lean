module

public import BandToCube
public import OffsetReplace

@[expose] public section
noncomputable section
namespace Korselt.Almost
open Finset
open scoped Classical
set_option autoImplicit false

variable {q Y a : ℕ} [NeZero q]
def baseline (Y : ℕ) (z ρ : ℝ) (i : ℕ) :=
  if i ∈ Ioc Y (4*Y) then ρ else smoothFlag z i

theorem cut_identity (hq : 4*Y < q) (ha : a ≤ Y) (b w : ℕ → ℝ) :
    (∑ m ∈ Ioc (2*Y) (3*Y), b (m-a) * b (m+a) * w m) = q * shiftSum (onBand Y q w) (fun x => b x.val) (a:ZMod q) := by
  have pq : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  rw [shiftSum,av,ZMod.card,mul_div_cancel₀ _ pq.ne']
  let S := (univ : Finset (ZMod q)).filter fun r => r.val ∈ Ioc (2*Y) (3*Y)
  let f (r : ZMod q) := b (r-a).val * (b (r+a).val * onBand Y q w r)
  have he : ∑ r ∈ S, f r = ∑ r, f r := by
    refine sum_subset (filter_subset _ _) ?_
    intro r hr hn
    have hn' : r.val ∉ Ioc (2*Y) (3*Y) := fun h => hn (mem_filter.mpr ⟨hr,h⟩)
    simp only [f,onBand,ite_eq_right hn',mul_zero]
  change _ = ∑ r, f r
  rw [← he]
  symm
  refine sum_bij' (fun r _ => r.val) (fun m _ => (m:ZMod q))
    (fun r hr => (mem_filter.mp hr).2) ?_ ?_ ?_ ?_
  · intro m hm
    have h := mem_Ioc.mp hm
    exact mem_filter.mpr ⟨mem_univ _, by rwa [ZMod.val_natCast_of_lt (by omega : m < q)]⟩
  · exact fun r _ => ZMod.natCast_zmod_val r
  · intro m hm
    have h := mem_Ioc.mp hm
    exact ZMod.val_natCast_of_lt (by omega)
  · intro r hr
    have hb := (mem_filter.mp hr).2
    have h := mem_Ioc.mp hb
    have sub : (r-a).val = r.val-a := by
      have hh : r-a = ((r.val-a:ℕ):ZMod q) := by
        rw [Nat.cast_sub (by omega),ZMod.natCast_zmod_val]
      rw [hh,ZMod.val_natCast_of_lt (by omega)]
    have add : (r+a).val = r.val+a := by
      have hh : r+a = ((r.val+a:ℕ):ZMod q) := by
        rw [Nat.cast_add,ZMod.natCast_zmod_val]
      rw [hh,ZMod.val_natCast_of_lt (by omega)]
    simp only [f,onBand,ite_eq_left hb,sub,add,mul_assoc]


theorem baseline_identity (hq : 4*Y < q) (ha : a ≤ Y) (z ρ : ℝ) (w : ℕ → ℝ) :
    ρ^2 * ∑ m ∈ Ioc (2*Y) (3*Y), w m =
    q * shiftSum (onBand Y q w) (fun x => baseline Y z ρ x.val) (a:ZMod q) := by
  rw [← cut_identity hq ha, mul_sum]
  apply sum_congr rfl
  intro m hm
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hm
  have ha1 : m-a ∈ Ioc Y (4*Y) := mem_Ioc.mpr (by omega)
  have ha2 : m+a ∈ Ioc Y (4*Y) := mem_Ioc.mpr (by omega)
  simp only [baseline,ite_eq_left ha1,ite_eq_left ha2,sq]

def centered (Y q : ℕ) (z ρ : ℝ) (x : ZMod q) : ℝ :=
  if x.val ∈ Ioc Y (4*Y) then smoothFlag z x.val - ρ else 0

#print axioms baseline_identity
end Korselt.Almost
