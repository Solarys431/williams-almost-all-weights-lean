module

public import BandBaseline

@[expose] public section
noncomputable section
namespace Korselt.Almost
open Finset
open scoped Classical
set_option autoImplicit false

variable {q Y : ℕ} [NeZero q]
theorem band_replace (hq : 4*Y < q) (z ρ : ℝ) (w : ℕ → ℝ)
    (hw : ∀ i, |w i| ≤ 1) (hr : |ρ| ≤ 1) {t : ℝ} (ht : 0 ≤ t)
    (hd : thirdMean (centered Y q z ρ) ≤ t^8) :
    ∑ a ∈ Icc 1 Y, |shifted Y a z w - ρ^2 * ∑ m ∈ Ioc (2*Y) (3*Y), w m| ≤
      (q:ℝ)^2 * (2*t) := by
  let b := fun x : ZMod q => baseline Y z ρ x.val
  let f (r : ZMod q) := |shiftSum (onBand Y q w) (flagMod q z) r -
      shiftSum (onBand Y q w) b r|
  have hb (x : ZMod q) : |b x| ≤ 1 := by
    unfold b baseline
    split
    · exact hr
    · exact flag_unit _ _
  have ha (x : ZMod q) : |onBand Y q w x| ≤ 1 := by
    unfold onBand
    split
    · exact hw _
    · norm_num
  have hh : (fun x => flagMod q z x - b x) = centered Y q z ρ := by
    funext x
    unfold b baseline flagMod centered
    split <;> simp
  have he : av f ≤ 2*t := replace_mean _ _ _ ha (fun _ => flag_unit _ _) hb ht (hh ▸ hd)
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
      rw [band_identity hq (mem_Icc.mp ha).2,baseline_identity hq (mem_Icc.mp ha).2 z ρ w,← mul_sub,abs_mul,abs_of_pos pq]
    _ ≤ (q:ℝ) * ∑ r, f r := by
      rw [← mul_sum, ← sum_image hi]
      exact mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => abs_nonneg _)) pq.le
    _ ≤ _ := by
      apply le_trans (mul_le_mul_of_nonneg_left ((div_le_iff₀ pq).mp he) pq.le)
      exact le_of_eq (by ring)


#print axioms band_replace
end Korselt.Almost
