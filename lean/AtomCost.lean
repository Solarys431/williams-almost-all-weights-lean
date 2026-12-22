module

public import EntropyScale

@[expose] public section
open Real Filter
namespace Korselt.Almost
set_option autoImplicit false

theorem atom_cost {τ η : ℝ} (ht : 0 < τ) (he : 0 < η) (hs : τ+η < 1) :
    ∀ᶠ X : ℕ in atTop, ∀ D p : ℝ, 0 < D → 0 < p →
      log (4*D) ≤ (η/4)*log X →
      log p ≤ -(1-τ-η/4)*log (2 * (scale τ X:ℝ)) →
      D * ((⌊(X:ℝ)^(1-τ-η)⌋₊:ℝ) * p ^ exactLow τ (scale τ X)) < 1/4 := by
  filter_upwards [entropy_scale ht (η/4) (by positivity), eventually_ge_atTop (2:ℕ)] with X hx hX
  intro D p hd hp hD hP
  have hx1 : (1:ℝ) < X := by exact_mod_cast hX
  have hx0 : (0:ℝ) < X := by linarith
  have hL := log_pos hx1
  let k := exactLow τ (scale τ X)
  have hc : 0 < 1-τ-η/4 := by linarith
  have hm := mul_le_mul_of_nonneg_left hx hc.le
  have hn := mul_le_mul_of_nonneg_left hP (Nat.cast_nonneg (α:=ℝ) k)
  have heq : (4*D) * ((X:ℝ)^(1-τ-η) * p^k) < 1 := by
    apply (log_lt_log_iff (by positivity) (by norm_num : (0:ℝ)<1)).mp
    rw [log_mul (by positivity) (by positivity),log_mul (by positivity : (X:ℝ)^(1-τ-η) ≠ 0) (by positivity),
        log_rpow hx0,log_pow,log_one]
    dsimp [k] at hn ⊢
    linarith only [hn,hm,hD,mul_pos he hL, mul_pos (mul_pos ht he) hL,
      mul_pos (mul_pos he he) hL]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (Nat.floor_le (Real.rpow_nonneg hx0.le (1-τ-η))) (pow_nonneg hp.le k)) hd.le)
  linarith only [heq]

#print axioms atom_cost
end Korselt.Almost
