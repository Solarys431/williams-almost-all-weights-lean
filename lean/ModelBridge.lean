module

public import ErrorModel

@[expose] public section

noncomputable section
namespace Korselt.Almost
open Finset Filter Real
open ArithmeticFunction hiding log id
open scoped Classical
set_option autoImplicit false

def periodicCount (z : ℕ → ℝ) (w : ℕ → ℕ → ℝ) (W Y a : ℕ) :=
  shifted Y a (z Y) (w W)

theorem comparison (z : ℕ → ℝ) {w : ℕ → ℕ → ℝ} (hc : UniformCube w)
    (δ : ℝ) (hd : 0 < δ) :
    ∃ W : ℕ, ∀ᶠ Y : ℕ in atTop,
    discrepancy Y (z Y) (periodicCount z w W Y) ≤ δ*(Y:ℝ)^2 := by
  obtain ⟨W,hW⟩ := hc (δ/1152) (by positivity)
  refine ⟨W,?_⟩
  filter_upwards [hW,powers_small (δ/2) (by positivity)] with Y hq hp
  obtain ⟨q,hlo,hhi,hne,hu⟩ := hq
  have hq' : (q:ℝ) ≤ 24*Y := by exact_mod_cast hhi
  have hsum := band_error hlo (z Y) (diffWeight (w W)) (by positivity : 0 ≤ δ / 1152) hu
  calc
    _ ≤ ∑ a ∈ Icc 1 Y, (δ/2 * (Y:ℝ) + |shifted Y a (z Y) (diffWeight (w W))|) := by
      apply sum_le_sum
      intro a ha
      rw [difference,periodicCount]
      refine (abs_sub_le _ (shifted Y a (z Y) vonMangoldt) _).trans (add_le_add ?_ le_rfl)
      rw [abs_sub_comm]
      exact hp a (mem_Icc.mp ha).2 _
    _ ≤ (Y:ℝ) * (δ/2 * Y) + (24 * (Y:ℝ))^2 * (δ/1152) := by
      rw [sum_add_distrib, sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
      exact add_le_add le_rfl (hsum.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) hq' 2) (by positivity)))
    _ = _ := by ring

#print axioms comparison
end Korselt.Almost
