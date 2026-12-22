module

public import Damping
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section
open Real Finset
noncomputable section
namespace Korselt.Almost
open Korselt.Selection
set_option autoImplicit false

theorem gen_bound (N : ℕ) {p x : ℝ} (h : p ∈ Set.Icc (0:ℝ) 1) (hx : 0 < x)
    (k : ℕ) :
    gen (fun _ : Fin N => p) univ x / x ^ k ≤ exp (N*p*(x-1)-k*log x) := by
  have hp := h.1
  have h1 := h.2
  rw [gen,prod_const,card_univ,Fintype.card_fin,exp_sub, ← log_pow,exp_log (by positivity)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [mul_assoc,exp_nat_mul]
  exact pow_le_pow_left₀ (by nlinarith) (by linarith [Real.add_one_le_exp (p*(x-1))]) _

theorem low_tail {N k : ℕ} {p d : ℝ} (h : p ∈ Set.Icc (0:ℝ) 1)
    (hd : 0 ≤ d) (hu : d ≤ 1) (hk : (k:ℝ) ≤ (1-d)*(N*p)) :
    gen (fun _ : Fin N => p) univ (1-d/2) / (1-d/2) ^ k ≤ exp (-(N*p*d^2/8)) := by
  have hx : 0 < 1-d/2 := by linarith
  apply (gen_bound N h hx k).trans
  apply exp_le_exp.mpr
  have hlog := one_sub_inv_le_log_of_pos hx
  have hk' := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α:=ℝ) k)
  have he : 0 ≤ N*p := mul_nonneg (Nat.cast_nonneg _) h.1
  apply le_trans (sub_le_sub_left hk' _)
  apply (mul_le_mul_iff_left₀ hx).mp
  have hx2 : 0 < 2-d := by linarith
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hk hd,
    mul_nonneg he (sq_nonneg d), mul_nonneg he (pow_nonneg hd 3)]

theorem high_tail {N k : ℕ} {p d : ℝ} (h : p ∈ Set.Icc (0:ℝ) 1)
    (hd : 0 ≤ d) (hu : d ≤ 1) (hk : (1+d)*(N*p) ≤ k) :
    gen (fun _ : Fin N => p) univ (1+d/2) / (1+d/2) ^ k ≤ exp (-(N*p*d^2/8)) := by
  have hx : 0 < 1+d/2 := by linarith
  apply (gen_bound N h hx k).trans
  apply exp_le_exp.mpr
  have hk' := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos hx)
    (Nat.cast_nonneg (α:=ℝ) k)
  have he : 0 ≤ N*p := mul_nonneg (Nat.cast_nonneg _) h.1
  apply le_trans (sub_le_sub_left hk' _)
  apply (mul_le_mul_iff_left₀ hx).mp
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hk hd,
    mul_nonneg he (sq_nonneg d),
    mul_nonneg (mul_nonneg he (sq_nonneg d)) (show 0 ≤ 1-d by linarith)]

#print axioms low_tail
#print axioms high_tail
#print axioms gen_bound
end Korselt.Almost
