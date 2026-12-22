module

public import Disk

@[expose] public section

/-! Elementary lower bound, uniform on the whole vertical line Re(s)=2.
The first coefficient is one and the tail is bounded by a telescoping sum. -/
set_option autoImplicit false
noncomputable section
namespace Korselt.Analytic
open DirichletCharacter Complex Finset Filter

variable {m : ℕ} (χ : DirichletCharacter ℂ m)

theorem term_two {s : ℂ} (hs : s.re = 2) (n : ℕ) (hn : 0 < n) :
    ‖LSeries.term (fun n => χ n) s n‖ ≤ 1 / (n:ℝ)^2 := by
  rw [LSeries.norm_term_eq, ite_eq_right hn.ne', hs, Real.rpow_two]
  exact div_le_div_of_nonneg_right (χ.norm_le_one _) (sq_nonneg _)

theorem tail_two {s : ℂ} (hs : s.re = 2) (n : ℕ) :
    ‖∑ j ∈ range (n+3), LSeries.term (fun k => χ k) s j - 1‖ ≤
      3/4 - 1/((n:ℝ)+2) := by
  induction n with
  | zero =>
    have hh := term_two χ hs 2 (by decide)
    norm_num [Finset.sum_range_succ, LSeries.term_of_ne_zero] at hh ⊢
    exact hh
  | succ n ih =>
    have hh := term_two χ hs (n+3) (by omega)
    rw [show n.succ + 3 = n + 3 + 1 by omega, sum_range_succ, add_sub_right_comm]
    refine le_trans (norm_add_le _ _) (le_trans (add_le_add ih hh) ?_)
    push_cast
    have ht : 1 / ((n:ℝ)+3)^2 ≤ 1 / ((n:ℝ)+2) - 1 / ((n:ℝ)+3) := by
      field_simp
      linarith
    rw [show (n:ℝ)+1+2 = n+3 by ring]
    linarith

theorem line_two_lower [NeZero m] {s : ℂ} (hs : s.re = 2) :
    1 / 4 ≤ ‖LFunction χ s‖ := by
  have hr : 1 < s.re := by linarith
  have hu : LSeriesSummable (fun n => χ n) s := (LSeriesSummable_iff (NeZero.ne m) χ).mpr hr
  have he : ‖LSeries (fun n => χ n) s - 1‖ ≤ 3 / 4 := by
    refine le_of_tendsto ((hu.hasSum.tendsto_sum_nat.sub_const 1).norm) ?_
    filter_upwards [eventually_ge_atTop (3:ℕ)] with n hn
    obtain ⟨k,rfl⟩ : ∃ k, n = k + 3 := ⟨n-3, by omega⟩
    exact (tail_two χ hs k).trans (sub_le_self _ (by positivity))
  rw [LFunction_eq_LSeries χ hr]
  have hh := norm_le_norm_sub_add (1:ℂ) (LSeries (fun n => χ n) s)
  rw [norm_one, norm_sub_rev] at hh
  linarith

#print axioms tail_two
#print axioms line_two_lower
end Korselt.Analytic
