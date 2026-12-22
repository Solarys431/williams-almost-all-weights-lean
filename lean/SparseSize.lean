module

public import FibreCounting

@[expose] public section
namespace Korselt.Almost
open Finset Filter Real
noncomputable section
set_option autoImplicit false

theorem sparse_size {α d β A : ℝ} {k : ℕ} (hd : 0 < d)
    (hk : 3 ≤ d*k) (hβ : β+2*d < α) :
    ∀ᶠ Y : ℕ in atTop, ∀ w N : ℕ,
    (2^w)^k ≤ ((2^k)^(2^k))^2 * (8*(2*Y)^2) →
    (Y:ℝ)^α ≤ ((Nat.log 2 (4*Y)+1:ℕ):ℝ)^2 * ((2:ℝ)^w * N) * log (3*Y:ℕ) →
    A * (Y:ℝ)^β ≤ N := by
  have hh : Tendsto (fun Y : ℕ => (Y:ℝ)^(α-(β+2*d))) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  filter_upwards [color_small hk,small_logs hd,hh.eventually_ge_atTop A,
    eventually_ge_atTop (1:ℕ)] with Y h1 h2 h3 hy w N hw hn
  have hp : (0:ℝ) < Y := by exact_mod_cast hy
  have hl := log_nonneg (by exact_mod_cast (show 1 ≤ 3*Y by omega) : (1:ℝ) ≤ (3*Y:ℕ))
  have hm := mul_le_mul h2 (h1 w hw) (by positivity) (by positivity)
  have he : (Y:ℝ)^α ≤ ((Y:ℝ)^d * (Y:ℝ)^d) * N :=
    hn.trans (le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right hm (by positivity)))
  have hh' := mul_le_mul_of_nonneg_right h3 (show 0 ≤ (Y:ℝ)^(β+2*d) by positivity)
  have hx : (Y:ℝ)^(α-(β+2*d)) * (Y:ℝ)^(β+2*d) = (Y:ℝ)^α := by
    rw [← rpow_add hp,sub_add_cancel]
  rw [hx] at hh'
  have ei : (Y:ℝ)^(β+2*d) = (Y:ℝ)^β*((Y:ℝ)^d * (Y:ℝ)^d) := by
    rw [two_mul,rpow_add hp,rpow_add hp d]
  rw [ei] at hh'
  apply le_of_mul_le_mul_left _ (show 0 < (Y:ℝ)^d*(Y:ℝ)^d by positivity)
  linarith only [he,hh']

#print axioms sparse_size
end
end Korselt.Almost
