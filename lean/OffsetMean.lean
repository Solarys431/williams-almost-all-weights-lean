module

public import SmoothCube

@[expose] public section
noncomputable section
namespace Korselt.Almost
open Finset
open scoped Classical
set_option autoImplicit false

variable {G : Type} [Fintype G] [AddCommGroup G]

def offsetMean (B g f : G → ℝ) (a : G) :=
  av fun m => B m * (g (m-a) * f (m+a))

theorem offset_error (B g f : G → ℝ) (hb : ∀ i, |B i| ≤ 1) (hg : ∀ i, |g i| ≤ 1) :
    (av fun a => |offsetMean B g f a|)^8 ≤ thirdMean f := by
  let h (a : G) : ℝ := if 0 ≤ offsetMean B g f a then 1 else -1
  have hh (i : G) : |h i| ≤ 1 := by unfold h; split <;> simp
  have he (a : G) : |offsetMean B g f a| = h a * offsetMean B g f a := by
    unfold h; split
    · rename_i hn; rw [abs_of_nonneg hn,one_mul]
    · rename_i hn; rw [abs_of_neg (lt_of_not_ge hn),neg_one_mul]
  have hp := smooth_cube B (fun i => h (-i)) g f hb (fun _ => hh _) hg
  simp_rw [he,offsetMean,← av_mul]
  rw [av_comm]
  apply le_trans _ hp
  apply le_of_eq
  congr 1
  unfold pairAvg
  refine congrArg av (funext fun m => ?_)
  rw [← av_shift (fun x => B m * (h (-(m-x)) * (g (m+m-x) * f x))) m]
  simp only [neg_sub,add_sub_cancel_right,add_sub_add_right_eq_sub]
  exact congrArg av (funext fun a => by rw [add_comm a m]; ring)

theorem reverse_offset (B g f : G → ℝ) :
    (av fun a => |offsetMean B f g a|) = av fun a => |offsetMean B g f a| := by
  unfold av
  congr 1
  refine Fintype.sum_equiv (Equiv.neg _) _ _ ?_
  intro i
  simp only [Equiv.neg_apply,offsetMean,sub_neg_eq_add,← sub_eq_add_neg]
  simp_rw [mul_comm (g _) (f _)]

#print axioms offset_error
end Korselt.Almost
