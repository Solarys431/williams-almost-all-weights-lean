module

public import CapChoice

@[expose] public section
noncomputable section
namespace Korselt.Almost
open Finset Filter Real
set_option autoImplicit false

theorem group_log {q D : ℕ} (hq : 1 < q) (hD : 1 ≤ D) (hs : D ≤ 2*q^2) :
    log (4*(D:ℝ)) ≤ 5 * log q := by
  have hq' : (2:ℝ) ≤ q := by exact_mod_cast hq
  have hD' : (1:ℝ) ≤ D := by exact_mod_cast hD
  have hh : 4*(D:ℝ) ≤ (q:ℝ)^5 := by
    calc
      _ ≤ 4 * (2*(q:ℝ)^2) := mul_le_mul_of_nonneg_left (by exact_mod_cast hs) (by norm_num)
      _ ≤ (q:ℝ)^3 * (q:ℝ)^2 := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right ((by norm_num : (4:ℝ)*2 ≤ 2^3).trans
          (pow_le_pow_left₀ (by norm_num) hq' 3)) (by positivity)
      _ = _ := by ring
  simpa only [log_pow,Nat.cast_ofNat] using log_le_log (by linarith : 0 < 4*(D:ℝ)) hh

theorem enough_gap {θ τ δ C : ℝ} (hd : 0 < δ) (hg : θ + 4*δ < τ) :
    ∀ᶠ Y : ℕ in atTop, ∀ q D : ℕ, 1 < q → 1 ≤ D → D ≤ 2*q^2 →
      log q ≤ C*(Y:ℝ)^θ*log Y →
      log (4*(D:ℝ)) < 4*(Y:ℝ)^τ * (radius δ Y / capK δ Y)^2 := by
  have hs : θ < τ-4*δ := by linarith
  have t : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [t.eventually (Altezza.crt_le (C:=25000*C) hs),
    cap_lower hd,eventually_ge_atTop (1:ℕ)] with Y h hk hy q D hq hD hsize he
  have hp : (0:ℝ) < Y := by exact_mod_cast hy
  have hk0 : (0:ℝ) < capK δ Y := by exact_mod_cast hk.1
  have hK : (capK δ Y:ℝ) ≤ (Y:ℝ)^δ := Nat.floor_le (by positivity)
  have he1 := group_log hq hD hsize
  change 25000*C*(Y:ℝ)^θ*log Y ≤ (Y:ℝ)^(τ-4*δ) at h
  have H : 2500 * log (4*(D:ℝ)) < (Y:ℝ)^(τ-4*δ) := by
    linarith only [h,he1,he,show 0 < (Y:ℝ)^(τ-4*δ) by positivity]
  have hK4 : (capK δ Y:ℝ)^4 ≤ (Y:ℝ)^(4*δ) := by
    rw [mul_comm (4:ℝ),show (4:ℝ)=(↑(4:ℕ):ℝ) by norm_num,rpow_mul_natCast (by positivity)]
    exact pow_le_pow_left₀ hk0.le hK 4
  have hh := mul_lt_mul_of_pos_right H (pow_pos hk0 4)
  have hs' := mul_le_mul_of_nonneg_left hK4 (by positivity : 0 ≤ (Y:ℝ)^(τ-4*δ))
  rw [←rpow_add hp,sub_add_cancel] at hs'
  unfold radius
  field_simp
  linarith only [hh,hs']

#print axioms enough_gap
end Korselt.Almost
