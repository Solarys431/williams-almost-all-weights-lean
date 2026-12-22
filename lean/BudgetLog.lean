module

public import PrunedSupply
public import SparseTails

@[expose] public section

namespace Korselt.Almost
open Finset Filter Real Korselt.Selection
noncomputable section
set_option autoImplicit false

theorem budget_of_log {N Y : ℕ} {p τ t gap D : ℝ} (hd : 1 < log Y)
    (hp : p ∈ Set.Icc (0:ℝ) 1) (hm : N*p = (Y:ℝ)^τ) (hD : 0 ≤ D)
    (hg : D * exp (-gap) < 1/4)
    (he : D * exp (-((Y:ℝ)^τ*(1/log Y)^2/8)) < 1/4)
    (ha : D * (⌊t⌋₊ * p ^ exactLow τ Y) < 1/4) :
    D * exp (-gap) + D *
    (gen (fun _ : Fin N => p) univ (1-(1/log Y)/2) / (1-(1/log Y)/2) ^ (exactLow τ Y - 1) +
     gen (fun _ : Fin N => p) univ (1+(1/log Y)/2) / (1+(1/log Y)/2) ^ (exactHigh τ Y + 1) +
     (⌊t⌋₊:ℝ) * p ^ exactLow τ Y) < 1 := by
  have hd0 : 0 < log Y := by linarith
  have hd1 : 1 / log Y < 1 := (div_lt_one hd0).mpr hd
  have hd2 : 0 ≤ 1 / log Y := by positivity
  have hw : 0 ≤ (1-1/log Y)*(Y:ℝ)^τ := mul_nonneg (by linarith) (by positivity)
  have hl : ((exactLow τ Y-1:ℕ):ℝ) ≤ (1-1/log Y)*(N*p) := by
    rw [hm, exactLow]
    by_cases h : 1 ≤ ⌈(1-1/log Y)*(Y:ℝ)^τ⌉₊
    · rw [Nat.cast_sub h,Nat.cast_one]
      linarith only [Nat.ceil_lt_add_one hw]
    · rw [Nat.sub_eq_zero_of_le (le_of_not_ge h),Nat.cast_zero]
      exact hw
  have hu : (1+1/log Y)*(N*p) ≤ ((exactHigh τ Y+1:ℕ):ℝ) := by
    rw [hm, exactHigh,Nat.cast_add,Nat.cast_one]
    exact (Nat.lt_floor_add_one _).le
  have h1 := mul_le_mul_of_nonneg_left (low_tail hp hd2 hd1.le hl) hD
  have h2 := mul_le_mul_of_nonneg_left (high_tail hp hd2 hd1.le hu) hD
  rw [hm] at h1 h2
  rw [mul_add D, mul_add D]
  linarith only [hg,he,h1,h2,ha]

#print axioms budget_of_log
end
end Korselt.Almost
