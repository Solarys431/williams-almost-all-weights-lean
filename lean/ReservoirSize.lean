module

public import ColorSmall

@[expose] public section
namespace Korselt.Almost
open Finset Filter Real
noncomputable section
set_option autoImplicit false

theorem reservoir_size {c d β A : ℝ} {k : ℕ} (hc : 0 < c) (hd : 0 < d)
    (hk : 3 ≤ d*k) (hβ : β+2*d < 1) :
    ∀ᶠ Y : ℕ in atTop, ∀ w N : ℕ,
    (2^w)^k ≤ ((2^k)^(2^k))^2 * (8*(2*Y)^2) →
    c*Y/2 ≤ ((Nat.log 2 (4*Y)+1:ℕ):ℝ)^2 * ((2:ℝ)^w * N) * log (3*Y:ℕ) →
    A * (Y:ℝ)^β ≤ N := by
  have hh : Tendsto (fun Y : ℕ => (Y:ℝ)^(1-(β+2*d))) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  filter_upwards [color_small hk,small_logs hd,hh.eventually_ge_atTop (2*A/c),
    eventually_ge_atTop (1:ℕ)] with Y h1 h2 h3 hy w N hw hn
  have hp : (0:ℝ) < Y := by exact_mod_cast hy
  have hl := log_nonneg (by exact_mod_cast (show 1 ≤ 3*Y by omega) : (1:ℝ) ≤ (3*Y:ℕ))
  have hm := mul_le_mul h2 (h1 w hw) (by positivity) (by positivity)
  have he : c*Y/2 ≤ ((Y:ℝ)^d * (Y:ℝ)^d) * N :=
    hn.trans (le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right hm (by positivity)))
  have ht := (div_le_iff₀ hc).mp h3
  have hh' := mul_le_mul_of_nonneg_right ht (show 0 ≤ (Y:ℝ)^(β+2*d) by positivity)
  have hx : (Y:ℝ)^(1-(β+2*d)) * (Y:ℝ)^(β+2*d) = Y := by
    rw [← rpow_add hp,sub_add_cancel,rpow_one]
  rw [mul_right_comm _ c, hx] at hh'
  have ei : (Y:ℝ)^(β+2*d) = (Y:ℝ)^β*((Y:ℝ)^d * (Y:ℝ)^d) := by
    rw [two_mul,rpow_add hp,rpow_add hp d]
  rw [ei] at hh'
  apply le_of_mul_le_mul_left _ (show 0 < (Y:ℝ)^d*(Y:ℝ)^d by positivity)
  linarith only [he,hh']

#print axioms reservoir_size
end
end Korselt.Almost
