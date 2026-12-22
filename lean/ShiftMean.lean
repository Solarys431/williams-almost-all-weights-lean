module

public import Cube

@[expose] public section
noncomputable section
namespace Korselt.Almost
open Finset
set_option autoImplicit false
variable {G : Type} [Fintype G] [AddCommGroup G]

def cubeMean (F : G → ℝ) :=
  av (fun t => av (fun u => av (fun v =>
    av (fun m => delta (delta (delta F t) u) v m))))

def shiftSum (F s : G → ℝ) (a : G) :=
  av fun m => s (m-a) * (s (m+a) * F m)

theorem mean_shift_error (F s : G → ℝ) (hs : ∀ i, |s i| ≤ 1) :
    (av fun a => |shiftSum F s a|)^8 ≤ cubeMean F := by
  let h (a : G) : ℝ := if 0 ≤ shiftSum F s a then 1 else -1
  have hh (i : G) : |h i| ≤ 1 := by unfold h; split <;> simp
  have he (a : G) : |shiftSum F s a| = h a * shiftSum F s a := by
    unfold h
    split
    · rename_i hn; rw [abs_of_nonneg hn,one_mul]
    · rename_i hn; rw [abs_of_neg (lt_of_not_ge hn),neg_one_mul]
  have hc := cube F h (fun x => s (-x)) s hh (fun i => hs _) hs
  simp only [neg_sub, show ∀ a m : G, s (a+m) = s (m+a) from fun a m => congrArg s (add_comm _ _)] at hc
  simp_rw [he]
  simpa only [pairAvg,shiftSum,av_mul,cubeMean,add_comm] using hc

#print axioms mean_shift_error
end Korselt.Almost
