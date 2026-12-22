module

public import HalfPlane

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Korselt.Analytic
open DirichletCharacter Finset

variable {m : ℕ} [NeZero m] {χ : DirichletCharacter ℂ m}

theorem one_period (hn : χ ≠ 1) : ∑ i ∈ range m, χ (i : ZMod m) = 0 := by
  refine Eq.trans ?_ (χ.sum_eq_zero_of_ne_one hn)
  refine sum_bij (fun i _ => (i : ZMod m)) (fun _ _ => mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro i hi j hj h
    have hh := congrArg ZMod.val h
    simpa [ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.mp hi),
      Nat.mod_eq_of_lt (mem_range.mp hj)] using hh
  · intro x _
    exact ⟨x.val, mem_range.mpr x.val_lt, ZMod.natCast_zmod_val x⟩

theorem partial_bound (hn : χ ≠ 1) (N : ℕ) :
    ‖∑ i ∈ range N, χ (i : ZMod m)‖ ≤ (m : ℝ) := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    rcases lt_or_ge N m with h|h
    · refine le_trans (norm_sum_le _ _) ?_
      calc
        _ ≤ ∑ _i ∈ range N, (1:ℝ) := sum_le_sum fun _ _ => χ.norm_le_one _
        _ ≤ m := by simpa using (show (N:ℝ) ≤ m by exact_mod_cast h.le)
    · have hp := NeZero.pos m
      have hh := ih (N-m) (by omega)
      have he : N = m + (N-m) := by omega
      conv_lhs => rw [he, sum_range_add, one_period hn, zero_add]
      simpa using hh


theorem partial_icc (hn : χ ≠ 1) (N : ℕ) :
    ‖∑ i ∈ Icc 1 N, χ (i : ZMod m)‖ ≤ (m : ℝ) := by
  have he : range (N+1) = insert 0 (Icc 1 N) := by
    ext i
    simp
    omega
  have hh := partial_bound hn (N+1)
  rw [he, sum_insert (by simp)] at hh
  have h0 : χ 0 = 0 := by
    by_cases h : m = 1
    · subst m
      exact (hn (Subsingleton.elim _ _)).elim
    · exact χ.map_zero' h
  simpa only [Nat.cast_zero,h0,zero_add] using hh

theorem integral_right (hn : χ ≠ 1) {s : ℂ} (hs : 1 < s.re) :
    LFunction χ s = s * ∫ t : ℝ in Set.Ioi 1,
      (∑ j ∈ Icc 1 ⌊t⌋₊, χ (j : ZMod m)) * (t : ℂ)^(-(s+1)) := by
  rw [LFunction_eq_LSeries χ hs]
  apply LSeries_eq_mul_integral _ (le_refl 0) (by linarith)
    ((LSeriesSummable_iff (NeZero.ne m) χ).mpr hs)
  refine Asymptotics.IsBigO.of_bound (m:ℝ) (Filter.Eventually.of_forall fun n => ?_)
  simpa using partial_icc hn n

#print axioms integral_right
#print axioms one_period
#print axioms partial_bound
end Korselt.Analytic
