module

public import Strip

@[expose] public section

/-! Mellin inversion for the continuous logarithmic cutoff.
The endpoint t=1 is included in the proof, with value zero. -/
set_option autoImplicit false
noncomputable section
namespace Korselt.Analytic
open Complex Filter MeasureTheory Set Asymptotics
open scoped Topology

def box : ℝ → ℂ := indicator (Ioc 0 1) (fun _ => 1)
def logBox (t : ℝ) : ℂ := Real.log t • box t

theorem logBox_transform {s : ℂ} (hs : 0 < s.re) :
    MellinConvergent logBox s ∧ mellin logBox s = - (s ^ 2)⁻¹ := by
  have hb : Integrable box := by
    exact (integrableOn_const (C := (1:ℂ)) (s := Ioc (0:ℝ) 1)
      (by simp [Real.volume_Ioc])).integrable_indicator measurableSet_Ioc
  have htop : box =O[atTop] (fun t : ℝ => t ^ (-(s.re+1))) := by
    apply IsBigO.of_bound 0
    filter_upwards [eventually_gt_atTop (1:ℝ)] with t ht
    simp [box, not_le.mpr ht]
  have hbot : box =O[𝓝[>] 0] (fun t : ℝ => t ^ (-(0:ℝ))) := by
    apply IsBigO.of_bound 1
    filter_upwards with t
    by_cases h : t ∈ Ioc (0:ℝ) 1 <;> simp [box, h]
  obtain ⟨hc, hd⟩ := mellin_hasDerivAt_of_isBigO_rpow
    hb.integrableOn.locallyIntegrableOn htop (lt_add_one _) hbot hs
  have hs0 : s ≠ 0 := by intro h; simp [h] at hs
  have he : mellin box =ᶠ[𝓝 s] (fun z : ℂ => z⁻¹) := by
    filter_upwards [continuous_re.continuousAt.eventually (lt_mem_nhds hs)] with z hz
    simpa only [one_div, box] using (hasMellin_one_Ioc (s := z) hz).2
  refine ⟨hc, ?_⟩
  have hd' := (hasDerivAt_id' s).inv hs0
  change mellin (fun t => Real.log t • box t) s = - (s ^ 2)⁻¹
  simpa only [neg_div, one_div] using hd.unique (hd'.congr_of_eventuallyEq he)

theorem logBox_eq {t : ℝ} (ht : 0 < t) :
    logBox t = ((min (Real.log t) 0 : ℝ) : ℂ) := by
  by_cases h : t ≤ 1
  · simp [logBox, box, ht, h, min_eq_left (Real.log_nonpos ht.le h), Complex.real_smul]
  · simp [logBox, box, h, min_eq_right (Real.log_nonneg (le_of_not_ge h))]

theorem logBox_cont {t : ℝ} (ht : 0 < t) : ContinuousAt logBox t := by
  have hc : ContinuousAt (fun v => ((min (Real.log v) 0 : ℝ) : ℂ)) t :=
    continuous_ofReal.continuousAt.comp ((Real.continuousAt_log ht.ne').min continuousAt_const)
  apply hc.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds ht] with v hv using logBox_eq hv

#print axioms logBox_transform
#print axioms logBox_cont
def line (u t : ℝ) : ℂ := u + t * I
@[simp] theorem line_re (u t : ℝ) : (line u t).re = u := by simp [line]
@[simp] theorem line_im (u t : ℝ) : (line u t).im = t := by simp [line]
theorem line_nz {u : ℝ} (hu : 0 < u) (t : ℝ) : line u t ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp [hu.ne'] at this

theorem norm_line_sq (u t : ℝ) : ‖line u t‖ ^ 2 = u ^ 2 + t ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, line_re, line_im]
  ring

theorem integrable_line_two : Integrable (fun t : ℝ => ((line 2 t)^2)⁻¹) := by
  have h : Continuous (fun t : ℝ => ((line 2 t)^2)⁻¹) :=
    Continuous.inv₀ (by unfold line; fun_prop) fun t => pow_ne_zero _ (line_nz (by norm_num) t)
  refine integrable_inv_one_add_sq.mono' h.aestronglyMeasurable (ae_of_all _ fun t => ?_)
  rw [norm_inv, norm_pow, norm_line_sq]
  exact (inv_le_inv₀ (by positivity) (by positivity)).mpr (by linarith)

theorem perron_kernel {v : ℝ} (hv : 0 < v) :
    (1 / (2 * Real.pi)) • (∫ t : ℝ, (v : ℂ) ^ (-line 2 t) / (line 2 t)^2) =
      ((max 0 (-Real.log v) : ℝ) : ℂ) := by
  have he (t : ℝ) : mellin logBox (line 2 t) = - ((line 2 t)^2)⁻¹ :=
    (logBox_transform (by simp : 0 < (line 2 t).re)).2
  have hi : VerticalIntegrable (mellin logBox) 2 := by
    change Integrable (fun t => mellin logBox (line 2 t))
    simp_rw [he]
    exact integrable_line_two.neg
  have h := mellinInv_mellin_eq 2 logBox hv
    (logBox_transform (by norm_num : 0 < ((2:ℝ):ℂ).re)).1 hi (logBox_cont hv)
  change (1 / (2 * Real.pi)) • (∫ t : ℝ, (v : ℂ) ^ (-line 2 t) •
    mellin logBox (line 2 t)) = logBox v at h
  simp_rw [he, smul_eq_mul, mul_neg, ← div_eq_mul_inv] at h
  rw [integral_neg, smul_neg, logBox_eq hv, neg_eq_iff_eq_neg] at h
  rw [h, ← Complex.ofReal_neg]
  rcases le_total (Real.log v) 0 with e | e
  · rw [min_eq_left e, max_eq_right (neg_nonneg.mpr e)]
  · rw [min_eq_right e, neg_zero, max_eq_left (neg_nonpos.mpr e)]

#print axioms perron_kernel
end Korselt.Analytic
