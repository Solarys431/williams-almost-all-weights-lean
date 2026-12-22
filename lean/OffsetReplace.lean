module

public import OffsetMean

@[expose] public section
noncomputable section
namespace Korselt.Almost
open Finset
open scoped Classical
set_option autoImplicit false

variable {G : Type} [Fintype G] [AddCommGroup G]
omit [AddCommGroup G] in
theorem av_add' (f g : G → ℝ) :
    av (fun x => f x + g x) = av f + av g := by
  simp only [av,sum_add_distrib,add_div]

theorem replace_mean (B s b : G → ℝ) (hb : ∀ i, |B i| ≤ 1) (hs : ∀ i, |s i| ≤ 1)
    (hc : ∀ i, |b i| ≤ 1) {t : ℝ} (ht : 0 ≤ t)
    (hd : thirdMean (fun x => s x - b x) ≤ t^8) :
    av (fun a => |shiftSum B s a - shiftSum B b a|) ≤ 2*t := by
  let f := fun x => s x - b x
  have H (g : G → ℝ) (hg : ∀ i, |g i| ≤ 1) : (av fun a => |offsetMean B g f a|) ≤ t :=
    le_of_pow_le_pow_left₀ (by decide : (8:ℕ) ≠ 0) ht ((offset_error B g f hb hg).trans hd)
  have he (a : G) : shiftSum B s a - shiftSum B b a =
      offsetMean B s f a + offsetMean B f b a := by
    unfold offsetMean shiftSum f av
    rw [← sub_div, ← add_div, ← sum_sub_distrib, ← sum_add_distrib]
    congr 1
    exact sum_congr rfl fun _ _ => by ring
  simp_rw [he]
  refine (av_mono (fun a => abs_add_le (offsetMean B s f a) (offsetMean B f b a))).trans ?_
  rw [av_add',reverse_offset B b f,two_mul]
  exact add_le_add (H s hs) (H b hc)

#print axioms replace_mean
end Korselt.Almost
