module

public import SharpWindow

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace Korselt.Almost
open Finset Filter Real

theorem Capped.lower {Y a q X l u n : ℕ} (h : Capped Y a q X l u n) :
    (2 * Y)^l ≤ n := by
  obtain ⟨hs, _, hk, _, _, hq, hp⟩ := h
  have hn := hs.1.2.1.2.1
  by_cases hy : Y = 0
  · subst Y
    rcases l with _ | l
    · simpa using hn.le
    · simp
  have hd : (∏ p ∈ n.primeFactors, p) ∣ n := by
    apply prod_primes_dvd n
    · exact fun p hmem => (Nat.mem_primeFactors.mp hmem).1.prime
    · exact fun p hmem => (Nat.mem_primeFactors.mp hmem).2.1
  calc
    _ ≤ (2*Y)^n.primeFactors.card := Nat.pow_le_pow_right (by omega) (by omega)
    _ = ∏ _p ∈ n.primeFactors, 2*Y := by simp
    _ ≤ ∏ p ∈ n.primeFactors, p := by
      apply Finset.prod_le_prod
      intro p hmem
      rcases hp p hmem with rfl | ⟨h1,_⟩ <;> omega
    _ ≤ n := Nat.le_of_dvd (by omega) hd

theorem log_scale_lower {τ z : ℝ} (ht : 0 < τ) (hz : z < 1) :
    ∀ᶠ X : ℕ in atTop, z * log (log X) / τ ≤ log (2 * (scale τ X : ℝ)) := by
  have tl : Tendsto (fun X : ℕ => log (log X)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have he : 0 < (1-z)/2 := by linarith
  filter_upwards [tl.eventually (isLittleO_log_id_atTop.bound he),
    tl.eventually (eventually_ge_atTop (-(log τ) / ((1-z)/2))),
    tl.eventually (eventually_ge_atTop 1), Omega22.tendsto_Y0 ht |>.eventually
      (eventually_ge_atTop 1), eventually_ge_atTop (2:ℕ)] with X hb hc hd hf hx
  have hl := log_pos (show (1:ℝ) < X by exact_mod_cast hx)
  have hll : 1 ≤ log (log X) := hd
  have hs : 1 ≤ scale τ X := Nat.le_floor (by norm_num; exact hf : (↑(1:ℕ) : ℝ) ≤ Omega22.Y0 τ X)
  have hsf : Omega22.Y0 τ X < (scale τ X:ℝ)+1 := Nat.lt_floor_add_one _
  have hsr : (1:ℝ) ≤ scale τ X := by exact_mod_cast hs
  have hlf : log (Omega22.Y0 τ X) ≤ log (2*(scale τ X:ℝ)) :=
    log_le_log (by linarith) (by linarith)
  apply le_trans _ hlf
  have hpp : 0 < log (log X) := by linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, id_eq, abs_of_pos hpp,
    abs_of_nonneg (Real.log_nonneg hll)] at hb
  have hh := (div_le_iff₀ he).mp hc
  unfold Omega22.Y0 Omega22.uu
  rw [log_rpow (by positivity), log_div (by positivity) hpp.ne', log_mul ht.ne' hl.ne']
  rw [one_div, inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (by linarith) ht.le

theorem large_values {τ : ℝ} (ht : 0 < τ) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ a q u n : ℕ,
    Capped (scale τ X) a q X (low τ (scale τ X)) u n →
      (X:ℝ)^(1-ε) ≤ n := by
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
  intro a q u n hn
  have hx : (1:ℝ) < X := by exact_mod_cast hX
  have hl := log_pos hx
  have hY' : 1 ≤ scale τ X := hY
  have hK : z*τ * log X / log (log X) ≤ (low τ (scale τ X):ℝ) := hk
  have hn0 := hn.1.1.2.1.2.1
  have hn1 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  apply (log_le_log_iff (by positivity) hn1).mp
  rw [log_rpow (by positivity)]
  have heq : z*z * log X = (z*τ*log X/log (log X)) * (z*log (log X)/τ) := by
    field_simp
  calc
    _ ≤ z*z * log X := mul_le_mul_of_nonneg_right hez hl.le
    _ = _ := heq
    _ ≤ (low τ (scale τ X):ℝ) * log (2 * (scale τ X:ℝ)) :=
        mul_le_mul hK hy (by positivity) (by positivity)
    _ ≤ log n := by
      rw [← log_pow]
      apply log_le_log (by positivity)
      exact_mod_cast hn.lower

#print axioms log_scale_lower
#print axioms large_values
#check @large_values
#print axioms Capped.lower
end Korselt.Almost
