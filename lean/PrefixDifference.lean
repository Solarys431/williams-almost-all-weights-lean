module

public import WindowSum
public import BandToCube
public import OffsetReplace

@[expose] public section
noncomputable section
namespace Korselt.Almost
open Finset
open scoped Classical
set_option autoImplicit false
namespace Window

variable {q Y : ℕ} [NeZero q]
theorem subtract_prefixes (hq : 4*Y < q) (z : ℝ) (w : ℕ → ℝ)
    {t : ℝ} (ht : 0 ≤ t) (h₂ : cubeMean (clip 0 (2*Y) q w) ≤ t^8)
    (h₃ : cubeMean (clip 0 (3*Y) q w) ≤ t^8) :
    ∑ a ∈ Icc 1 Y, |shifted Y a z w| ≤ (q:ℝ)^2 * (2*t) := by
  let f (r : ZMod q) := |shiftSum (onBand Y q w) (flagMod q z) r|
  let pre (N : ℕ) (r : ZMod q) := shiftSum (clip 0 N q w) (flagMod q z) r
  have hh (N : ℕ) (hn : cubeMean (clip 0 N q w) ≤ t^8) :
      av (fun r => |pre N r|) ≤ t :=
    le_of_pow_le_pow_left₀ (by decide : (8:ℕ) ≠ 0) ht
      ((mean_shift_error _ _ (fun _ => flag_unit _ _)).trans hn)
  have cut (x : ZMod q) :
      onBand Y q w x = clip 0 (3*Y) q w x - clip 0 (2*Y) q w x := by
    unfold onBand clip
    simp only [mem_Ioc]
    split_ifs <;> first | omega | ring
  have he : av f ≤ 2*t := by
    have H (r : ZMod q) : shiftSum (onBand Y q w) (flagMod q z) r =
        pre (3*Y) r - pre (2*Y) r := by
      unfold pre shiftSum av
      simp_rw [cut,mul_sub,sum_sub_distrib,sub_div]
    refine (av_mono (f:=f) (g:=fun r => |pre (3*Y) r| + |pre (2*Y) r|)
      (fun r => by unfold f; rw [H]; exact abs_sub _ _)).trans ?_
    rw [av_add',two_mul t]
    exact add_le_add (hh _ h₃) (hh _ h₂)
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


#print axioms subtract_prefixes
end Window
end Korselt.Almost
