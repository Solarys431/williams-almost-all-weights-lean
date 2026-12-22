module

public import ExactWindow

@[expose] public section
namespace Korselt.Almost
open Finset Filter Real
set_option autoImplicit false

theorem entropy_scale {τ : ℝ} (ht : 0 < τ) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop,
      (1-ε)*log X ≤ (exactLow τ (scale τ X):ℝ) * log (2 * (scale τ X:ℝ)) := by
  let z := 1 - min ε 1 / 2
  have hz : z < 1 := by unfold z; have := lt_min he (by norm_num : (0:ℝ) < 1); linarith
  have hz0 : 0 < z := by unfold z; linarith [min_le_right ε (1:ℝ)]
  have hez : 1-ε ≤ z*z := by unfold z; nlinarith [min_le_left ε (1:ℝ)]
  have ht' := mul_lt_of_lt_one_left ht hz
  have tl : Tendsto (fun X : ℕ => log (log X)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [log_scale_lower ht hz, Omega22.low_eventually ht (z*τ)
      (mul_pos hz0 ht) ht',tl.eventually (eventually_gt_atTop 0),
      (Omega22.scale_atTop ht).eventually (eventually_ge_atTop 1),
      eventually_ge_atTop (2:ℕ)] with X hy hk h2 hY hX
  have hx : (1:ℝ) < X := by exact_mod_cast hX
  have hl := log_pos hx
  have hY' : 1 ≤ scale τ X := hY
  have hK : z*τ * log X / log (log X) ≤ (low τ (scale τ X):ℝ) := hk
  have hw : low τ (scale τ X) ≤ exactLow τ (scale τ X) := Nat.floor_le_ceil _
  have heq : z*z * log X = (z*τ*log X/log (log X)) * (z*log (log X)/τ) := by
    field_simp
  calc
    _ ≤ z*z * log X := mul_le_mul_of_nonneg_right hez hl.le
    _ = _ := heq
    _ ≤ (low τ (scale τ X):ℝ) * log (2 * (scale τ X:ℝ)) :=
        mul_le_mul hK hy (by positivity) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hw) (log_nonneg (by
      exact_mod_cast (show 1 ≤ 2 * scale τ X by omega)))


#print axioms entropy_scale
end Korselt.Almost
