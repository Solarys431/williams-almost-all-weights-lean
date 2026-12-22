module

public import CutPrimes

@[expose] public section
noncomputable section
namespace Korselt.Almost
open Finset Filter Real
set_option autoImplicit false

theorem polylog_small (A : ℝ) (hA : 0 < A) :
    ∀ᶠ T : ℕ in atTop, A * log ((T:ℝ)^16)^3 ≤ T := by
  let B := A * 16^3
  have hb : 0 < B := by unfold B; positivity
  have h := (isLittleO_log_rpow_rpow_atTop 3
    (by norm_num : (0:ℝ)<1)).bound (by positivity : 0 < 1 / B)
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually h] with T ht'
  change ‖log T ^ (3:ℝ)‖ ≤ 1 / B * ‖(T:ℝ)^(1:ℝ)‖ at ht'
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),
    Real.rpow_ofNat,rpow_one] at ht'
  rw [log_pow]
  push_cast
  calc
    _ = B * log T ^ 3 := by unfold B; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left ht' hb.le).trans_eq (by
      rw [← mul_assoc, mul_one_div_cancel hb.ne',one_mul])

theorem cuts_small (C : ℝ) (hc : 0 < C) :
    ∀ᶠ T : ℕ in atTop, ∀ {Y L : ℕ}, 0 < L → 2*L ≤ T → L*Y ≤ T →
    let X := ((T^16:ℕ):ℝ)
    C * X^(3/4:ℝ) * log (2 * L) + √X * (log X)^3 / log 2 +
            T * (log X)^2 ≤ X / 40 / (2*L) ∧
      (log X)^2 * (2*(L:ℝ)*Y) ≤ X / 40 := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h2 := log_pos (by norm_num : (1:ℝ)<2)
  filter_upwards [polylog_small C hc,polylog_small (1/log 2) (by positivity),
    polylog_small 1 one_pos,eventually_ge_atTop (400:ℕ),
    ht.eventually (tendsto_log_atTop.eventually_ge_atTop 1)] with T hC hA hB hT hl
  intro Y L hL hLT hLY
  dsimp only
  push_cast
  have ht1 : (400:ℝ) ≤ T := by exact_mod_cast hT
  have ht0 : (1:ℝ) ≤ T := by linarith
  have hl1 : (1:ℝ) ≤ L := by exact_mod_cast hL
  have hl2 : (2:ℝ)*L ≤ T := by exact_mod_cast hLT
  have hly : (L:ℝ)*Y ≤ T := by exact_mod_cast hLY
  have h16 : (T:ℝ) ≤ (T:ℝ)^16 := le_self_pow₀ ht0 (by decide)
  have hl16 : 1 ≤ log ((T:ℝ)^16) := le_trans hl (log_le_log (by linarith) h16)
  have hlog : log (2*(L:ℝ)) ≤ log ((T:ℝ)^16)^3 :=
    (log_le_log (by linarith) (hl2.trans h16)).trans (le_self_pow₀ hl16 (by decide))
  have hs : log ((T:ℝ)^16)^2 ≤ T := (pow_le_pow_right₀ hl16
      (show 2 ≤ (3:ℕ) by decide)).trans (by simpa using hB)
  have hr : ((T:ℝ)^16)^(3/4:ℝ) = (T:ℝ)^12 := by
    rw [←rpow_natCast_mul (by positivity)]
    norm_num
  have hsq : √((T:ℝ)^16) = (T:ℝ)^8 := by
    rw [sqrt_eq_rpow,←rpow_natCast_mul (by positivity)]
    norm_num
  rw [hr,hsq]
  have h3 := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hlog hc.le).trans hC)
    (show 0 ≤ (T:ℝ)^12 by positivity)
  have h4 := mul_le_mul_of_nonneg_left hA (show 0 ≤ (T:ℝ)^8 by positivity)
  have h5 := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α:=ℝ) T)
  have hi : (T:ℝ)^9 ≤ (T:ℝ)^13 := pow_le_pow_right₀ ht0 (by decide)
  have hj : (T:ℝ)^2 ≤ (T:ℝ)^13 := pow_le_pow_right₀ ht0 (by decide)
  have hk : (T:ℝ)^15 ≤ (T:ℝ)^16 := pow_le_pow_right₀ ht0 (by decide)
  have hb : (T:ℝ)^14 * 400 ≤ (T:ℝ)^15 := by
    rw [show (T:ℝ)^15 = (T:ℝ)^14 * T by ring]
    exact mul_le_mul_of_nonneg_left ht1 (by positivity)
  constructor
  · rw [le_div_iff₀ (by positivity)]
    apply le_trans (b := 3*(T:ℝ)^13 * T)
    · apply mul_le_mul _ hl2 (by positivity) (by positivity)
      simp only [div_eq_mul_inv] at h4 ⊢
      linarith only [h3,h4,h5,hi,hj]
    · linarith only [hb,hk,show (0:ℝ) ≤ (T:ℝ)^14 by positivity]
  · have hh := mul_le_mul hs hly (by positivity) (by positivity)
    have h6 : (T:ℝ)^2 ≤ (T:ℝ)^14 := pow_le_pow_right₀ ht0 (by decide)
    linarith only [hh,h6,hb,hk,show (0:ℝ) ≤ (T:ℝ)^14 by positivity]

#print axioms cuts_small
end Korselt.Almost
