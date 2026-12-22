module

public import WidePrune
public import UnitMix

@[expose] public section
noncomputable section
namespace Korselt.Almost
open Finset Filter Real
set_option autoImplicit false

theorem cube_log {A β : ℝ} (hA : 0 < A) (hb : 1/2 < β) :
    ∀ᶠ Y : ℕ in atTop, A * √(6*Y:ℕ) * log (6*Y:ℕ)^3 ≤ (Y:ℝ)^β := by
  let B := A * √6 * 8
  have hB : 0 < B := by unfold B; positivity
  have h := (isLittleO_log_rpow_rpow_atTop 3
    (by linarith : 0 < β - 1/2)).bound (by positivity : 0 < 1 / B)
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually h,eventually_ge_atTop (6:ℕ)] with Y hY hy
  have he : (6:ℝ) ≤ Y := by exact_mod_cast hy
  have hp : (0:ℝ) < Y := by linarith
  change ‖log Y ^ (3:ℝ)‖ ≤ 1 / B * ‖(Y:ℝ)^(β-1/2)‖ at hY
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),
    Real.rpow_ofNat] at hY
  have hlog : log (6*(Y:ℝ)) ≤ 2*log Y := by
    rw [log_mul (by norm_num) hp.ne']
    linarith [log_le_log (by norm_num : (0:ℝ)<6) he]
  have h3 := pow_le_pow_left₀ (log_nonneg (by linarith)) hlog 3
  have h4 : B * log Y ^ 3 ≤ (Y:ℝ)^(β-1/2) := by
    exact (mul_le_mul_of_nonneg_left hY hB.le).trans_eq (by
      rw [← mul_assoc,mul_one_div_cancel hB.ne',one_mul])
  push_cast
  rw [sqrt_mul (by norm_num : (0:ℝ) ≤ 6),sqrt_eq_rpow (Y:ℝ)]
  calc
    _ ≤ A * (√6 * (Y:ℝ)^(1/2:ℝ)) * (2*log Y)^3 :=
       mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = (Y:ℝ)^(1/2:ℝ) * (B * log Y ^ 3) := by unfold B; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ (Y:ℝ)^(1/2:ℝ))).trans_eq
       (by rw [←rpow_add hp,show (1:ℝ)/2+(β-1/2) = β by ring])

theorem conductor_error {σ θ β B C : ℝ} (hb : σ+θ < β) (hB : 0 < B) (hC : 0 < C) :
    ∀ᶠ Y : ℕ in atTop, ∀ q M : ℕ, 1 < q → 0 < M → M ≤ q^2 →
      log q ≤ C*(Y:ℝ)^θ*log Y →
      32 * B * ((6*Y:ℕ):ℝ)^σ * log (2*M) ≤ (Y:ℝ)^β * log 2 := by
  let A := 96 * B * (6:ℝ)^σ * C / log 2
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (Altezza.crt_le (C:=A) hb),
    eventually_ge_atTop (1:ℕ)] with Y h hy q M hq hm hmq he
  have h2 := log_pos (by norm_num : (1:ℝ)<2)
  have hy0 : (0:ℝ) < Y := by exact_mod_cast hy
  have hq' : (2:ℝ) ≤ q := by exact_mod_cast hq
  have hm' : (0:ℝ) < M := by exact_mod_cast hm
  have hL : log (2*M) ≤ 3 * log q := by
    have H := log_le_log hm' (by exact_mod_cast hmq : (M:ℝ) ≤ (q:ℝ)^2)
    rw [log_pow] at H
    push_cast at H
    rw [log_mul (by norm_num) hm'.ne']
    linarith [log_le_log (by norm_num : (0:ℝ)<2) hq']
  change A * (Y:ℝ)^(σ+θ) * log Y ≤ (Y:ℝ)^β at h
  rw [rpow_add hy0] at h
  push_cast
  rw [mul_rpow (by norm_num) hy0.le]
  apply le_trans (mul_le_mul_of_nonneg_left (hL.trans
    (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 3))) (by positivity))
  apply le_trans _ (mul_le_mul_of_nonneg_right h h2.le)
  exact le_of_eq (by unfold A; field_simp; ring)

#print axioms conductor_error
#print axioms cube_log
end Korselt.Almost
