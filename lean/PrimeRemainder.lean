module

public import Reservoir
public import Mathlib.NumberTheory.Chebyshev

@[expose] public section
noncomputable section
namespace Korselt.Almost
open Finset Filter Real
open ArithmeticFunction hiding log id
open scoped Classical
set_option autoImplicit false

def smoothFlag (z : ℝ) (t : ℕ) : ℝ :=
  if ∀ p ∈ t.primeFactors, (p:ℝ) ≤ z then 1 else 0

def both (a : ℕ) (z : ℝ) (m : ℕ) : ℝ :=
  smoothFlag z (m-a) * smoothFlag z (m+a)

def shifted (Y a : ℕ) (z : ℝ) (w : ℕ → ℝ) : ℝ :=
  ∑ m ∈ Ioc (2*Y) (3*Y), both a z m * w m

theorem flag_unit (z : ℝ) (m : ℕ) : |smoothFlag z m| ≤ 1 := by
  unfold smoothFlag
  split <;> simp

theorem both_prod {Y a m : ℕ} (ha : a ≤ Y) (hm : 2*Y < m) (z : ℝ) :
    both a z m = smoothFlag z ((m-a)*(m+a)) := by
  unfold both smoothFlag
  rw [Nat.primeFactors_mul (by omega) (by omega)]
  simp only [mem_union, or_imp, forall_and]
  split_ifs <;> norm_num <;> tauto

theorem prime_cut {Y a : ℕ} (ha : a ≤ Y) (z : ℝ) :
    logMass Y a z = ∑ m ∈ Ioc (2*Y) (3*Y) with m.Prime, both a z m * vonMangoldt m := by
  unfold logMass supply
  rw [sum_filter]
  refine sum_congr rfl ?_
  intro m hm
  obtain ⟨hb,hp⟩ := mem_filter.mp hm
  rw [both_prod ha (mem_Ioc.mp hb).1, vonMangoldt_apply_prime hp]
  unfold smoothFlag
  split <;> simp_all only [one_mul,zero_mul]

theorem power_error {Y a : ℕ} (ha : a ≤ Y) (z : ℝ) :
    |shifted Y a z vonMangoldt - logMass Y a z| ≤
      Chebyshev.psi (3*Y:ℕ) - Chebyshev.theta (3*Y:ℕ) := by
  rw [prime_cut ha, shifted, ← sum_filter_add_sum_filter_not
    (Ioc (2*Y) (3*Y)) Nat.Prime, add_sub_cancel_left,
    Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (sum_le_sum (g := fun n => vonMangoldt n) ?_) ?_
  · intro n hn
    rw [abs_mul, abs_of_nonneg vonMangoldt_nonneg]
    apply mul_le_of_le_one_left vonMangoldt_nonneg
    rw [both,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (flag_unit _ _)).trans (flag_unit _ _)
  · apply sum_le_sum_of_subset_of_nonneg
    · exact filter_subset_filter _ (Ioc_subset_Ioc (by omega) le_rfl)
    · exact fun _ _ _ => vonMangoldt_nonneg

#print axioms power_error
end Korselt.Almost
