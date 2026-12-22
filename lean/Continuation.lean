module

public import Partial
public import LineTwo

@[expose] public section

/-! Continuation of the partial-sum integral via the Mellin transform.
Uses neither GRH nor primitive characters. -/
set_option autoImplicit false
noncomputable section
namespace Korselt.Analytic
open DirichletCharacter Complex Finset Filter Set MeasureTheory Asymptotics
open scoped Topology
variable {m : ℕ} [NeZero m] {χ : DirichletCharacter ℂ m}

def staircase (χ : DirichletCharacter ℂ m) (t : ℝ) : ℂ :=
  ∑ j ∈ Finset.Icc 1 ⌊t⌋₊, χ (j : ZMod m)

omit [NeZero m] in
theorem stair_local (χ : DirichletCharacter ℂ m) :
    LocallyIntegrableOn (staircase χ) (Ioi 0) := by
  have hh : LocallyIntegrableOn (fun t : ℝ => (1:ℂ) *
      ∑ j ∈ Finset.Icc 1 ⌊t⌋₊, χ (j : ZMod m)) (Ici 0) :=
    locallyIntegrableOn_mul_sum_Icc _ le_rfl (locallyIntegrableOn_const _)
  simp only [one_mul] at hh
  exact hh.mono_set Set.Ioi_subset_Ici_self

theorem stair_diff (hn : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (mellin (staircase χ)) (-s) := by
  refine mellin_differentiableAt_of_isBigO_rpow (a := 0) (b := -s.re-1)
    (stair_local χ) ?_ (by simp; exact hs) ?_ (by rw [neg_re]; linarith)
  · refine IsBigO.of_bound (m:ℝ) (Eventually.of_forall fun t => ?_)
    simpa [staircase] using partial_icc hn ⌊t⌋₊
  · refine IsBigO.of_bound 0 ?_
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with t ht
    have hh := Nat.floor_eq_zero.mpr ht
    simp [staircase,hh]

theorem integral_extended (hn : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    LFunction χ s = s * ∫ t : ℝ in Ioi 1, staircase χ t * (t : ℂ)^(-(s+1)) := by
  let U := {z : ℂ | 0 < z.re}
  let F := fun z : ℂ => z * mellin (staircase χ) (-z)
  have he (z : ℂ) : F z = z * ∫ t : ℝ in Ioi 1, staircase χ t * (t : ℂ)^(-(z+1)) := by
    unfold F mellin
    congr 1
    have hcut : (fun t : ℝ => (t:ℂ)^(-z-1) • staircase χ t) =
        (Ici (1:ℝ)).indicator (fun t => staircase χ t * (t:ℂ)^(-(z+1))) := by
      funext t
      by_cases ht : 1 ≤ t
      · rw [indicator_of_mem (show t ∈ Ici (1:ℝ) from ht), smul_eq_mul, mul_comm,
          show -z-1 = -(z+1) by ring]
      · have hfloor := Nat.floor_eq_zero.mpr (not_le.mp ht)
        rw [indicator_of_notMem (show t ∉ Set.Ici (1:ℝ) from ht)]
        simp [staircase,hfloor]
    rw [hcut, setIntegral_indicator measurableSet_Ici, Set.inter_eq_right.mpr
      (Ici_subset_Ioi.mpr zero_lt_one), integral_Ici_eq_integral_Ioi]
  have hU : IsOpen U := isOpen_lt continuous_const continuous_re
  have hd : DifferentiableOn ℂ F U := by
    intro z hz
    exact (differentiableAt_id.mul ((stair_diff hn hz).comp z
      differentiableAt_id.neg)).differentiableWithinAt
  have h2 : (2 : ℂ) ∈ U := by norm_num [U]
  have hw : LFunction χ =ᶠ[𝓝 (2:ℂ)] F := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
      (by norm_num : (2:ℂ) ∈ {z : ℂ | 1 < z.re})] with z hz
    rw [he, integral_right hn hz]
    rfl
  have h := ((differentiable_LFunction hn).differentiableOn.analyticOnNhd hU
    ).eqOn_of_preconnected_of_eventuallyEq (hd.analyticOnNhd hU)
      (convex_halfSpace_re_gt 0).isPreconnected h2 hw
  exact (h (show s ∈ U from hs)).trans (he s)

#print axioms integral_extended
end Korselt.Analytic
