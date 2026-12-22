module

public import ShiftBox

@[expose] public section
noncomputable section
namespace Korselt.Almost
open Finset
open scoped Classical
set_option autoImplicit false

variable {G : Type} [Fintype G] [AddCommGroup G]

/-- On (m,a) shift first by (t,0) then by (u,u).
    The mask on m must be invariant along d. -/
theorem one_box (h f g B : G → ℝ) (d : G →+ G) (hh : ∀ a, |h a| ≤ 1)
    (hg : ∀ x, |g x| ≤ 1)
    (hi : ∀ x t, B (x + d t) = B x) :
    (pairAvg fun m a => h a * (B m * (g (a-m) * f (a+m))))^4 ≤ av (fun m => B m ^ 4) * boxMean d f := by
  have P := line_cs (fun m a => B m * (g (a-m)*f (a+m))) h (0 : G →+ G) d hh
  simp only [AddMonoidHom.zero_apply, sub_zero, add_zero, hi] at P
  rw [show (4:ℕ) = 2*2 by decide,pow_mul]
  unfold boxMean
  rw [← av_mul]
  refine (pow_le_pow_left₀ (sq_nonneg _) P 2 |>.trans (av_sq _)).trans (av_mono ?_)
  intro t
  let k := fun x => g x * g (x - d t)
  have hk : ∀ x, |k x| ≤ 1 := by
    intro x
    unfold k
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hg x)).trans (hg _)
  let F := fun m a => B m ^ 2 * delta f (d t) (a+m)
  have h2 := line_cs F k (AddMonoidHom.id G) d hk
  simp only [AddMonoidHom.id_apply] at h2
  have he (m a : G) : B m * (g (a-m)*f (a+m)) *
      (B m * (g (a-(m+d t))*f (a+(m+d t)))) = k (a-m) * F m a := by
    unfold k F delta
    rw [← sub_sub, ← add_assoc]
    ring
  simp_rw [he]
  rw [← av_mul]
  refine h2.trans (av_mono ?_)
  intro u
  let L := delta (delta f (d t)) (d u + d u)
  have id (m a : G) : F m a * F (m+d u) (a+d u) = B m ^ 4 * L (a+m) := by
    unfold F L
    rw [hi,show a+d u+(m+d u)=a+m+(d u+d u) by abel]
    unfold delta
    ring
  simp_rw [id]
  unfold pairAvg
  rw [av_comm]
  simp_rw [av_mul,av_shift]
  unfold av
  simp only [← sum_mul]
  exact le_of_eq (by unfold L; ring)

#print axioms one_box
end Korselt.Almost
