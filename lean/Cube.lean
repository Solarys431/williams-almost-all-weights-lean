module

public import MeanCube

@[expose] public section
noncomputable section
namespace Korselt.Almost
set_option autoImplicit false
variable {G : Type} [Fintype G] [AddCommGroup G]

def pairAvg (F : G → G → ℝ) := av (fun a => av (fun m => F m a))
def delta (f : G → ℝ) (t x : G) := f x * f (x+t)

theorem shift_avg (F : G → G → ℝ) (c : G → G) :
    pairAvg (fun m a => F m (a+c m)) = pairAvg F := by
  unfold pairAvg
  rw [av_comm, av_comm (fun a m => F m a)]
  simp_rw [av_shift]

theorem shear (F : G → G → ℝ) (g : G → ℝ) (c : G →+ G) (hg : ∀ i, |g i| ≤ 1) :
    (pairAvg fun m a => g (a-c m)*F m a)^2 ≤
      av (fun t => pairAvg fun m a => F m a * F (m+t) (a+c t)) := by
  rw [← shift_avg (fun m a => g (a-c m)*F m a) c]
  simp only [add_sub_cancel_right]
  unfold pairAvg
  simp_rw [av_mul]
  refine (av_cs g (fun a => av (fun m => F m (a+c m))) hg).trans ?_
  simp_rw [av_product]
  rw [av_comm]
  apply av_mono
  intro t
  have he := shift_avg (fun m a => F m a * F (m+t) (a+c t)) c
  simp only [map_add, ← add_assoc]
  exact le_of_eq he

theorem cube (F h f g : G → ℝ) (hh : ∀ i, |h i| ≤ 1)
    (hf : ∀ i, |f i| ≤ 1) (hg : ∀ i, |g i| ≤ 1) :
    (pairAvg fun m a => h a * (f (a-m) * (g (a+m) * F m)))^8 ≤
    av (fun t => av (fun u => av (fun v =>
      av (fun m => delta (delta (delta F t) u) v m)))) := by
  have step1 := shear (fun m a => f (a-m) * (g (a+m)*F m)) h (0 : G →+ G) hh
  simp only [AddMonoidHom.zero_apply, sub_zero, add_zero] at step1
  rw [show (8:ℕ) = 2*2*2 by decide,pow_mul,pow_mul]
  refine (pow_le_pow_left₀ (sq_nonneg _) step1 2 |>.trans (av_sq _)
    |> fun ht => pow_le_pow_left₀ (sq_nonneg _) ht 2).trans ?_
  refine (av_sq _).trans (av_mono ?_)
  intro t
  let f' (x : G) := f x * f (x-t)
  let g' (x : G) := g x * g (x+t)
  have hf' (x : G) : |f' x| ≤ 1 := by
    unfold f'
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right (hf _) (abs_nonneg _)).trans (by rw [one_mul]; exact hf _)
  have hg' (x : G) : |g' x| ≤ 1 := by
    unfold g'
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right (hg _) (abs_nonneg _)).trans (by rw [one_mul]; exact hg _)
  have step2 := shear (fun m a => g' (a+m)*delta F t m) f' (AddMonoidHom.id G) hf'
  simp only [AddMonoidHom.id_apply] at step2
  have e1 (m a : G) : f (a-m)*(g (a+m)*F m)*(f (a-(m+t))*(g (a+(m+t))*F (m+t))) =
      f' (a-m)*(g' (a+m)*delta F t m) := by
    unfold f' g' delta
    rw [← sub_sub,← add_assoc]
    ring
  simp_rw [e1]
  refine (pow_le_pow_left₀ (sq_nonneg _) step2 2).trans ((av_sq _).trans (av_mono ?_))
  intro u
  let g'' (x : G) := g' x * g' (x+(u+u))
  have hg'' (x : G) : |g'' x| ≤ 1 := by
    unfold g''
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right (hg' _) (abs_nonneg _)).trans (by rw [one_mul]; exact hg' _)
  have e2 (m a : G) : g' (a+m)*delta F t m*(g' (a+u+(m+u))*delta F t (m+u)) =
      g'' (a+m)*delta (delta F t) u m := by
    unfold g''
    rw [show a+u+(m+u) = a+m+(u+u) by abel]
    unfold delta
    ring
  simp_rw [e2]
  have step3 := shear (fun m _a => delta (delta F t) u m) g'' (-(AddMonoidHom.id G)) hg''
  simpa only [AddMonoidHom.neg_apply, AddMonoidHom.id_apply, sub_neg_eq_add, pairAvg,
    av_const, delta] using step3

#print axioms cube
end Korselt.Almost
