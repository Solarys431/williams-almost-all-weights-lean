module

public import PrimeRemainder
public import ShiftMean

@[expose] public section
noncomputable section
namespace Korselt.Almost
open Finset Filter Real
open scoped Classical
set_option autoImplicit false

variable {q Y a : ℕ} [NeZero q]
def onBand (Y q : ℕ) (w : ℕ → ℝ) (r : ZMod q) :=
  if r.val ∈ Ioc (2*Y) (3*Y) then w r.val else 0

def flagMod (q : ℕ) (z : ℝ) (r : ZMod q) := smoothFlag z r.val

theorem band_identity (hq : 4*Y < q) (ha : a ≤ Y) (z : ℝ) (w : ℕ → ℝ) :
    shifted Y a z w = q * shiftSum (onBand Y q w) (flagMod q z) (a:ZMod q) := by
  have pq : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  rw [shiftSum,av,ZMod.card,mul_div_cancel₀ _ pq.ne']
  let S := (univ : Finset (ZMod q)).filter fun r => r.val ∈ Ioc (2*Y) (3*Y)
  let f (r : ZMod q) := flagMod q z (r-a) * (flagMod q z (r+a) * onBand Y q w r)
  have he : ∑ r ∈ S, f r = ∑ r, f r := by
    refine sum_subset (filter_subset _ _) ?_
    intro r hr hn
    have hn' : r.val ∉ Ioc (2*Y) (3*Y) := fun h => hn (mem_filter.mpr ⟨hr,h⟩)
    simp only [f,onBand,ite_eq_right hn',mul_zero]
  change _ = ∑ r, f r
  rw [← he,shifted]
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
    simp only [f,flagMod,onBand,both,ite_eq_left hb,sub,add,mul_assoc]

theorem band_error (hq : 4*Y < q) (z : ℝ) (w : ℕ → ℝ)
    {t : ℝ} (ht : 0 ≤ t) (h : cubeMean (onBand Y q w) ≤ t^8) :
    ∑ a ∈ Icc 1 Y, |shifted Y a z w| ≤ (q:ℝ)^2 * t := by
  let f (r : ZMod q) := |shiftSum (onBand Y q w) (flagMod q z) r|
  have H := mean_shift_error (onBand Y q w) (flagMod q z) (fun _ => flag_unit _ _)
  have he : av f ≤ t := le_of_pow_le_pow_left₀ (by decide : (8:ℕ) ≠ 0) ht (H.trans h)
  rw [av,ZMod.card] at he
  have pq : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hi : Set.InjOn (fun a : ℕ => (a:ZMod q)) (↑(Icc 1 Y) : Set ℕ) := by
    intro a ha b hb eq
    have ha' := mem_Icc.mp ha
    have hb' := mem_Icc.mp hb
    simpa only [ZMod.val_natCast_of_lt (by omega : a < q),
      ZMod.val_natCast_of_lt (by omega : b < q)] using congrArg ZMod.val eq
  calc
    _ = ∑ a ∈ Icc 1 Y, (q:ℝ) * f a := by
      refine sum_congr rfl fun a ha => ?_
      rw [band_identity hq (mem_Icc.mp ha).2,abs_mul,abs_of_pos pq]
    _ ≤ (q:ℝ) * ∑ r, f r := by
      rw [← mul_sum, ← sum_image hi]
      exact mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => abs_nonneg _)) pq.le
    _ ≤ _ := by
      apply le_trans (mul_le_mul_of_nonneg_left ((div_le_iff₀ pq).mp he) pq.le)
      exact le_of_eq (by ring)

#print axioms band_error
#print axioms band_identity
end Korselt.Almost
