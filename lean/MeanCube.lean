module

public import Moments
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Group.Equiv.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section

noncomputable section
namespace Korselt.Almost
open Finset
set_option autoImplicit false
variable {G : Type} [Fintype G] [AddCommGroup G]

def av (f : G → ℝ) : ℝ := (∑ x, f x) / Fintype.card G

theorem av_const (b : ℝ) : av (fun _ : G => b) = b := by
  have hc : (0:ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  rw [av,sum_const,card_univ,nsmul_eq_mul]
  field_simp

theorem av_shift (f : G → ℝ) (t : G) : av (fun x => f (x+t)) = av f := by
  unfold av
  congr 1
  exact Fintype.sum_equiv (Equiv.addRight t) _ _ (fun _ => rfl)

omit [AddCommGroup G] in
theorem av_comm (f : G → G → ℝ) :
    av (fun x => av (f x)) = av (fun y => av (fun x => f x y)) := by
  unfold av
  simp only [div_eq_mul_inv, ← sum_mul]
  rw [sum_comm]

omit [AddCommGroup G] in
theorem av_mul (b : ℝ) (f : G → ℝ) : av (fun x => b*f x) = b*av f := by
  rw [av,av,← mul_sum,mul_div_assoc]

omit [AddCommGroup G] in
theorem av_mono {f g : G → ℝ} (h : ∀ i, f i ≤ g i) : av f ≤ av g :=
  div_le_div_of_nonneg_right (sum_le_sum (fun i _ => h i)) (by positivity)

theorem av_cs (g f : G → ℝ) (hg : ∀ i, |g i| ≤ 1) :
    av (fun i => g i*f i)^2 ≤ av (fun i => f i ^ 2) := by
  have h := sum_mul_sq_le_sq_mul_sq univ g f
  have hh : ∑ i, g i ^ 2 ≤ (Fintype.card G : ℝ) := by
    calc
      _ ≤ ∑ _i : G, (1:ℝ) := sum_le_sum fun i _ => by
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hg i) 2
      _ = _ := by simp
  have hc : (0:ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  rw [av,av,div_pow]
  apply le_trans (div_le_div_of_nonneg_right
    (h.trans (mul_le_mul_of_nonneg_right hh (by positivity))) (by positivity))
  exact le_of_eq (by field_simp)

theorem av_sq (f : G → ℝ) : (av f)^2 ≤ av (fun i => f i^2) := by
  simpa only [one_mul] using av_cs (fun _ => 1) f (fun _ => by simp)

theorem av_product (f : G → ℝ) :
    (av f)^2 = av (fun t => av (fun m => f m * f (m+t))) := by
  rw [av_comm]
  simp_rw [av_mul, show ∀ m : G, av (fun t => f (m+t)) = av f by
    intro m; simp_rw [add_comm m]; exact av_shift f m]
  rw [sq]
  unfold av
  simp only [← sum_mul]
  ring

end Korselt.Almost
