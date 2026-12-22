module

public import HalfPlane

@[expose] public section

/-! A logarithmic-derivative estimate independent of the choice of branch. -/
set_option autoImplicit false
noncomputable section
namespace Korselt.Analytic
open DirichletCharacter Complex Metric Set Filter
open scoped Topology

theorem derivative_disk {F : ℂ → ℂ} {M R r ε : ℝ} {w : ℂ}
    (hd : DifferentiableOn ℂ F (ball 0 R)) (h0 : F 0 = 0)
    (bound : ∀ z ∈ ball (0:ℂ) R, (F z).re ≤ M)
    (hm : 0 < M) (he : 0 < ε) (hwr : ‖w‖ + ε ≤ r) (hr : r < R) :
    ‖deriv F w‖ ≤ (2*M*r/(R-r))/ε := by
  have hw (z : ℂ) (hz : z ∈ closedBall w ε) : ‖z‖ ≤ r := by
    have hh := norm_le_norm_sub_add z w
    rw [mem_closedBall, dist_eq_norm] at hz
    linarith
  have hsub : closedBall w ε ⊆ ball (0:ℂ) R :=
    fun z hz => mem_ball_zero_iff.mpr ((hw z hz).trans_lt hr)
  apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le he (hd.diffContOnCl_ball hsub)
  intro z hz
  have hs := sphere_subset_closedBall hz
  have hp := hw z hs
  have hR : 0 < R := by linarith [norm_nonneg w]
  have hr0 : 0 < r := by linarith [norm_nonneg w]
  have h := Complex.borelCaratheodory_zero hm hd bound hR (hsub hs) h0
  exact h.trans (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hp (by positivity))
    (sub_pos.mpr hr) (by linarith))

theorem L_disk {m : ℕ} [NeZero m] {χ : DirichletCharacter ℂ m}
    (grh : Ipotesi.GRH) (hn : χ ≠ 1) {s w : ℂ} {M R r ε : ℝ}
    (hm : 0 < M) (he : 0 < ε) (hwr : ‖w‖ + ε ≤ r) (hr : r < R)
    (hU : ∀ z ∈ ball (0:ℂ) R, s + z ∈ rightHalf)
    (bound : ∀ z ∈ ball (0:ℂ) R,
      ‖LFunction χ (s + z)‖ ≤ Real.exp M * ‖LFunction χ s‖) :
    ‖deriv (LFunction χ) (s+w) / LFunction χ (s+w)‖ ≤ (2*M*r/(R-r))/ε := by
  obtain ⟨F,_,hF⟩ := log_branch grh hn
  have hR : 0 < R := by linarith [norm_nonneg w]
  have hs : s ∈ rightHalf := by simpa using hU 0 (mem_ball_self hR)
  let f := fun z => F (s+z) - F s
  have hd (z) (hz : z ∈ ball (0:ℂ) R) :
      HasDerivAt f (deriv (LFunction χ) (s+z) / LFunction χ (s+z)) z := by
    have h := (hF (s+z) (hU z hz)).2
    simpa only [one_mul, mul_one, Function.comp_def, f] using
      (h.comp z ((hasDerivAt_id' z).const_add s)).sub_const (F s)
  have hw : w ∈ ball (0:ℂ) R := mem_ball_zero_iff.mpr (by linarith)
  rw [← (hd w hw).deriv]
  refine derivative_disk (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt)
    (by simp [f]) ?_ hm he hwr hr
  intro z hz
  have hh := bound z hz
  rw [← (hF (s+z) (hU z hz)).1, ← (hF s hs).1,
    Complex.norm_exp, Complex.norm_exp, ← Real.exp_add, Real.exp_le_exp] at hh
  unfold f
  rw [Complex.sub_re]
  linarith

#print axioms derivative_disk
#print axioms L_disk
end Korselt.Analytic
