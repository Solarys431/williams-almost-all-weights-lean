module

public import ScartoNonUnita
public import ClassLawGRH

@[expose] public section
noncomputable section
namespace Korselt.Almost
open Finset Filter Real
set_option autoImplicit false

theorem color_small {d : ℝ} {k : ℕ} (hk : 3 ≤ d*k) :
    ∀ᶠ Y : ℕ in atTop, ∀ w : ℕ,
    (2^w)^k ≤ ((2^k)^(2^k))^2 * (8*(2*Y)^2) → (2:ℝ)^w ≤ (Y:ℝ)^d := by
  let A := ((2^k)^(2^k))^2 * 32
  have hk0 : k ≠ 0 := by intro e; subst k; norm_num at hk
  filter_upwards [eventually_ge_atTop A,eventually_ge_atTop (1:ℕ)] with Y hY hY1 w hw
  have hy : (1:ℝ) ≤ Y := by exact_mod_cast hY1
  have h : (2^w)^k ≤ Y^3 := hw.trans (calc
    _ = A * Y^2 := by unfold A; ring
    _ ≤ Y * Y^2 := Nat.mul_le_mul_right _ hY
    _ = _ := by ring)
  apply le_of_pow_le_pow_left₀ hk0 (by positivity)
  have he : (((2:ℝ)^w)^k) ≤ (Y:ℝ)^3 := by exact_mod_cast h
  apply he.trans
  rw [← rpow_mul_natCast (by positivity),←rpow_natCast]
  exact rpow_le_rpow_of_exponent_le hy (by simpa using hk)

theorem small_logs {d : ℝ} (hd : 0 < d) :
    ∀ᶠ Y : ℕ in atTop, ((Nat.log 2 (4*Y)+1:ℕ):ℝ)^2 * log (3*Y:ℕ) ≤ (Y:ℝ)^d := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hb := (isLittleO_log_rpow_rpow_atTop 3 hd).bound (by norm_num : (0:ℝ)<1/100)
  filter_upwards [ht.eventually hb,eventually_ge_atTop (4:ℕ),
    ht.eventually (tendsto_log_atTop.eventually_ge_atTop 1)] with Y h hy h1
  change ‖log Y ^ (3:ℝ)‖ ≤ 1 / 100 * ‖(Y:ℝ)^d‖ at h
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity), rpow_ofNat] at h
  have hi : (4:ℝ) ≤ Y := by exact_mod_cast hy
  have hp : (0:ℝ) < Y := by linarith
  have hl : 1 ≤ log Y := h1
  have h2 : (Nat.log 2 (4*Y):ℝ) * log 2 ≤ log (4 * (Y:ℝ)) := by
    rw [← log_pow]
    apply log_le_log (by positivity)
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : 4*Y ≠ 0)
  rw [log_mul (by norm_num) hp.ne'] at h2
  have h3 : ((Nat.log 2 (4*Y)+1:ℕ):ℝ) ≤ 5 * log Y := by
    rw [Nat.cast_add,Nat.cast_one]
    have hlo : (1:ℝ)/2 ≤ log 2 := by linarith [log_two_gt_d9]
    linarith [mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg (α:=ℝ) (Nat.log 2 (4*Y))),
      log_le_log (by norm_num : (0:ℝ)<4) hi]
  have h4 : log (3*Y:ℕ) ≤ 2 * log Y := by
    rw [Nat.cast_mul,log_mul (by positivity) hp.ne']
    push_cast
    linarith [log_le_log (by norm_num : (0:ℝ)<3) (by linarith : (3:ℝ) ≤ Y)]
  have he := mul_le_mul (pow_le_pow_left₀ (by positivity) h3 2) h4
    (log_nonneg (by exact_mod_cast (show 1 ≤ 3*Y by omega))) (sq_nonneg _)
  linarith [show 0 ≤ log Y ^ 3 by positivity]

#print axioms small_logs
#print axioms color_small
end Korselt.Almost
