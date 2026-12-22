module

public import VolumePrefix
public import PrefixDifference
public import ModelBridge

@[expose] public section
noncomputable section
namespace Korselt.Almost
open Finset
open scoped Classical
set_option autoImplicit false
namespace Window

open Filter Real
open ArithmeticFunction hiding log id

def InitialU3 (w : ℕ → ℕ → ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → ∃ W : ℕ, ∀ᶠ n : ℕ in atTop,
    raw 0 n (diffWeight (w W)) ≤ t^8 * (window 0 n).card

theorem initial_comparison (z : ℕ → ℝ) {w : ℕ → ℕ → ℝ} (hc : InitialU3 w)
    (δ : ℝ) (hd : 0 < δ) :
    ∃ W : ℕ, ∀ᶠ Y : ℕ in atTop,
    discrepancy Y (z Y) (periodicCount z w W Y) ≤ δ*(Y:ℝ)^2 := by
  obtain ⟨W,hW⟩ := hc (δ/2304) (by positivity)
  refine ⟨W,?_⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp hW
  filter_upwards [eventually_ge_atTop N, powers_small (δ/2) (by positivity),
    eventually_ge_atTop (1:ℕ)] with Y hY hp hy
  let q := 12*Y+1
  have hn : NeZero q := ⟨by unfold q; omega⟩
  have hq' : (q:ℝ) ≤ 24*Y := by exact_mod_cast (show q ≤ 24*Y by unfold q; omega)
  have hsum := subtract_prefixes (q:=q) (Y:=Y) (by unfold q; omega)
    (z Y) (diffWeight (w W)) (by positivity : 0 ≤ δ / 2304)
    (prefix_bound (by unfold q; omega) _ (hN (2*Y) (by omega)))
    (prefix_bound (by unfold q; omega) _ (hN (3*Y) (by omega)))
  calc
    _ ≤ ∑ a ∈ Icc 1 Y, (δ/2 * (Y:ℝ) + |shifted Y a (z Y) (diffWeight (w W))|) := by
      apply sum_le_sum
      intro a ha
      rw [difference,periodicCount]
      refine (abs_sub_le _ (shifted Y a (z Y) vonMangoldt) _).trans (add_le_add ?_ le_rfl)
      rw [abs_sub_comm]
      exact hp a (mem_Icc.mp ha).2 _
    _ ≤ (Y:ℝ) * (δ/2 * Y) + (24 * (Y:ℝ))^2 * (2*(δ/2304)) := by
      rw [sum_add_distrib, sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
      exact add_le_add le_rfl (hsum.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) hq' 2) (by positivity)))
    _ = _ := by ring

#print axioms initial_comparison
end Window
end Korselt.Almost
