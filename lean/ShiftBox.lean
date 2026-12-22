module

public import ShiftMean

@[expose] public section
noncomputable section
namespace Korselt.Almost
open Finset
open scoped Classical
set_option autoImplicit false

variable {G : Type} [Fintype G] [AddCommGroup G]

def boxMean (d : G →+ G) (f : G → ℝ) :=
  av fun t => av fun u => av fun m => delta (delta f (d t)) (d u + d u) m

theorem line_cs (F : G → G → ℝ) (g : G → ℝ) (c d : G →+ G) (hg : ∀ i, |g i| ≤ 1) :
    (pairAvg fun m a => g (a-c m)*F m a)^2 ≤
      av (fun t => pairAvg fun m a => F m a * F (m+d t) (a+c (d t))) := by
  rw [← shift_avg (fun m a => g (a-c m)*F m a) c]
  simp only [add_sub_cancel_right]
  have hs (t : G) := shift_avg (fun m a => F m a * F (m+d t) (a+c (d t))) c
  simp_rw [← hs]
  unfold pairAvg
  simp_rw [av_mul]
  refine (av_cs g (fun a => av (fun m => F m (a+c m))) hg).trans ?_
  rw [av_comm]
  apply av_mono
  intro a
  let f (m : G) := F m (a+c m)
  have he : av f = av (fun m => av (fun t => f (m+d t))) := by
    rw [av_comm]
    simp_rw [av_shift,av_const]
  have hh := av_sq (fun m => av (fun t => f (m+d t)))
  rw [← he] at hh
  simp_rw [fun m => av_product (fun t => f (m+d t))] at hh
  rw [av_comm] at hh
  refine hh.trans ?_
  apply av_mono
  intro t
  rw [av_comm]
  have aux (m : G) : av (fun u => f (u+d m) * f (u+d (m+t))) =
      av (fun u => f u * f (u+d t)) := by
    simp_rw [map_add, ← add_assoc]
    exact av_shift (fun u => f u * f (u+d t)) (d m)
  simp_rw [aux,av_const]
  unfold f
  simp_rw [map_add,← add_assoc]
  exact le_rfl
end Korselt.Almost
