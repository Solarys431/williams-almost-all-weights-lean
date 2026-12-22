module

public import Parallelogram

@[expose] public section
noncomputable section
namespace Korselt.Almost
open Finset
open scoped Classical
set_option autoImplicit false

variable {G : Type} [Fintype G] [AddCommGroup G]
def twiceMap : G →+ G := AddMonoidHom.id G + AddMonoidHom.id G
def thirdMean (f : G → ℝ) :=
  av fun t => av fun u => av fun v =>
    av fun x => delta (delta (delta f t) u) (v+v) x

theorem smooth_cube (B h g f : G → ℝ) (hb : ∀ z, |B z| ≤ 1) (hh : ∀ z, |h z| ≤ 1)
    (hg : ∀ z, |g z| ≤ 1) :
    (pairAvg fun x z => B z * (h (z-x) * (g (z+z-x) * f x)))^8 ≤ thirdMean f := by
  have P := shear (fun x z => h (z-x) * (g (z+z-x)*f x)) B (0 : G →+ G) hb
  simp only [AddMonoidHom.zero_apply, sub_zero, add_zero] at P
  rw [show (8:ℕ) = 2*2*2 by decide,pow_mul,pow_mul]
  refine (pow_le_pow_left₀ (sq_nonneg _) P 2 |>.trans (av_sq _)
    |> fun ht => pow_le_pow_left₀ (sq_nonneg _) ht 2).trans ?_
  refine (av_sq _).trans (av_mono ?_)
  intro t
  let k := fun x => h x * h (x-t)
  let l := fun x => g x * g (x-t)
  have hk : ∀ x, |k x| ≤ 1 := by
    intro x; unfold k; rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hh x)).trans (hh _)
  have hl : ∀ x, |l x| ≤ 1 := by
    intro x; unfold l; rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hg x)).trans (hg _)
  have P2 := shear (fun x z => l (z+z-x)*delta f t x) k (AddMonoidHom.id G) hk
  simp only [AddMonoidHom.id_apply] at P2
  have eq (x z : G) : h (z-x)*(g (z+z-x)*f x)*(h (z-(x+t))*(g (z+z-(x+t))*f (x+t))) =
      k (z-x)*(l (z+z-x)*delta f t x) := by
    unfold k l delta
    rw [← sub_sub,← sub_sub]
    ring
  simp_rw [eq]
  refine (pow_le_pow_left₀ (sq_nonneg _) P2 2).trans ((av_sq _).trans (av_mono ?_))
  intro u
  let j := fun y => l (-y) * l (-y+u)
  have hj : ∀ x, |j x| ≤ 1 := by
    intro x; unfold j; rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hl _)).trans (hl _)
  have he (x z : G) : l (z+z-x)*delta f t x*(l (z+u+(z+u)-(x+u))*delta f t (x+u)) =
      j (x-twiceMap z)*delta (delta f t) u x := by
    unfold j delta
    have dd : twiceMap z = z + z := rfl
    rw [dd,neg_sub,show z+u+(z+u)-(x+u)=z+z-x+u by abel]
    ring
  simp_rw [he]
  have P3 := shear (fun _z x => delta (delta f t) u x) j twiceMap hj
  unfold pairAvg at *
  rw [av_comm]
  simpa only [av_const,delta,twiceMap,AddMonoidHom.add_apply,AddMonoidHom.id_apply] using P3

#print axioms smooth_cube
end Korselt.Almost
