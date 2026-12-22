module

public import ClassError

@[expose] public section
noncomputable section
namespace Korselt.Almost
open Finset Filter Real
set_option autoImplicit false

theorem size_cut {θ : ℝ} (ht : 0 < θ) {Y L : ℕ} (hy : 12 ≤ Y)
    (hL : 0 < L) (hb : L ≤ (12*Y^2)^⌊level θ Y⌋₊) :
    log (((3*Y*L)^16:ℕ):ℝ) ≤ (16*(2+3*(6:ℝ)^θ)) * (Y:ℝ)^θ * log Y := by
  have yr : (12:ℝ) ≤ Y := by exact_mod_cast hy
  have yp : 0 < (Y:ℝ) := by linarith
  have lp : 0 < (L:ℝ) := by exact_mod_cast hL
  have logY : 0 ≤ log Y := log_nonneg (by linarith)
  have he : log L ≤ (⌊level θ Y⌋₊:ℝ) * log (12 * (Y:ℝ)^2) := by
    rw [← log_pow]
    apply log_le_log lp
    exact_mod_cast hb
  have hfl : (⌊level θ Y⌋₊:ℝ) ≤ (6:ℝ)^θ * (Y:ℝ)^θ := by
    rw [← mul_rpow (by norm_num) yp.le]
    exact Nat.floor_le (Real.rpow_nonneg (by positivity : 0 ≤ 6*(Y:ℝ)) θ)
  have hi : log (12*(Y:ℝ)^2) ≤ 3*log Y := by
    rw [log_mul (by norm_num) (by positivity),log_pow]
    push_cast
    linarith [log_le_log (by norm_num : (0:ℝ)<12) yr]
  have hlog := he.trans ((mul_le_mul_of_nonneg_left hi (by positivity)).trans
    (mul_le_mul_of_nonneg_right hfl (by positivity)))
  have ht1 := one_le_rpow (by linarith : 1 ≤ (Y:ℝ)) ht.le
  have h3 := log_le_log (by norm_num : (0:ℝ)<3) (by linarith : (3:ℝ) ≤ Y)
  push_cast
  rw [log_pow,log_mul (by positivity) lp.ne',log_mul (by norm_num) yp.ne']
  push_cast
  linarith only [h3,hlog,mul_le_mul_of_nonneg_right ht1 logY]

#print axioms size_cut
end Korselt.Almost
