/-
Per il passaggio «GRH → HypD» (richiesta di Astra, 19 dicembre): un maggiorante integrabile sulla retta verticale.
Per `σ > 1/2` e `m ≥ 1`:

    log (8 m (4 + |t|)) / (σ² + t²) ≤ 72 · log (2m) · (1 + |t|)^(-3/2),

la funzione a destra è integrabile su ℝ, e quindi l'integrale di quella a sinistra è al più `C · log (2m)`
con `C` che non dipende da `m` (qui nemmeno da `σ`). Nessuna ipotesi analitica.
-/
module

public import Mathlib

@[expose] public section

set_option autoImplicit false

open MeasureTheory

namespace Korselt

/-- Il maggiorante puntuale. -/
theorem maggiorante_puntuale (σ : ℝ) (hσ : 1 / 2 < σ) (m : ℕ) (hm : 1 ≤ m) (t : ℝ) :
    Real.log (8 * (m : ℝ) * (4 + |t|)) / (σ ^ 2 + t ^ 2) ≤
      72 * Real.log (2 * (m : ℝ)) * (1 + |t|) ^ (-(3 / 2 : ℝ)) := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have ht0 : 0 ≤ |t| := abs_nonneg t
  have hu1 : (1 : ℝ) ≤ 1 + |t| := by linarith
  have hu0 : (0 : ℝ) < 1 + |t| := by linarith
  have hL : Real.log 2 ≤ Real.log (2 * (m : ℝ)) := Real.log_le_log (by norm_num) (by linarith)
  have hl2 := Real.log_two_gt_d9
  have hL1 : 1 ≤ 2 * Real.log (2 * (m : ℝ)) := by linarith
  have hL0 : 0 ≤ Real.log (2 * (m : ℝ)) := by linarith
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have h2m : (2 * (m : ℝ)) ≠ 0 := (by linarith : (0 : ℝ) < 2 * (m : ℝ)).ne'
  have h42m : (4 * (2 * (m : ℝ))) ≠ 0 := (by linarith : (0 : ℝ) < 4 * (2 * (m : ℝ))).ne'
  have h4t : (4 + |t|) ≠ 0 := (by linarith : (0 : ℝ) < 4 + |t|).ne'
  have e1 : Real.log (8 * (m : ℝ) * (4 + |t|)) =
      Real.log 4 + Real.log (2 * (m : ℝ)) + Real.log (4 + |t|) := by
    rw [show 8 * (m : ℝ) * (4 + |t|) = 4 * (2 * (m : ℝ)) * (4 + |t|) by ring,
      Real.log_mul h42m h4t, Real.log_mul (by norm_num) h2m]
  have hlogu : Real.log (4 + |t|) ≤ Real.log 4 + Real.log (1 + |t|) := by
    rw [← Real.log_mul (by norm_num) hu0.ne']
    exact Real.log_le_log (by linarith) (by linarith)
  have hA1 : (1 : ℝ) ≤ (1 + |t|) ^ ((1 : ℝ) / 2) := Real.one_le_rpow hu1 (by norm_num)
  have hlogu2 : Real.log (1 + |t|) ≤ 2 * (1 + |t|) ^ ((1 : ℝ) / 2) := by
    have h := Real.log_le_rpow_div hu0.le (by norm_num : (0 : ℝ) < 1 / 2)
    have e : (1 + |t|) ^ ((1 : ℝ) / 2) / (1 / 2) = 2 * (1 + |t|) ^ ((1 : ℝ) / 2) := by ring
    linarith
  have hnum : Real.log (8 * (m : ℝ) * (4 + |t|)) ≤
      9 * (Real.log (2 * (m : ℝ)) * (1 + |t|) ^ ((1 : ℝ) / 2)) := by
    have p1 : Real.log (2 * (m : ℝ)) * 1 ≤
        Real.log (2 * (m : ℝ)) * (1 + |t|) ^ ((1 : ℝ) / 2) := mul_le_mul_of_nonneg_left hA1 hL0
    have p2 : 1 * (1 + |t|) ^ ((1 : ℝ) / 2) ≤
        2 * Real.log (2 * (m : ℝ)) * (1 + |t|) ^ ((1 : ℝ) / 2) :=
      mul_le_mul_of_nonneg_right hL1 (by linarith)
    rw [e1]
    linarith
  have hs : 1 / 4 ≤ σ ^ 2 := by nlinarith
  have hden : (1 + |t|) ^ 2 / 8 ≤ σ ^ 2 + t ^ 2 := by
    have habs : |t| ^ 2 = t ^ 2 := sq_abs t
    nlinarith [sq_nonneg (|t| - 1)]
  have hpow : (1 + |t|) ^ (-(3 / 2 : ℝ)) * (1 + |t|) ^ 2 = (1 + |t|) ^ ((1 : ℝ) / 2) := by
    rw [← Real.rpow_natCast (1 + |t|) 2, ← Real.rpow_add hu0]
    congr 1
    norm_num
  have hB0 : 0 ≤ (1 + |t|) ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg hu0.le _
  have hden0 : 0 < σ ^ 2 + t ^ 2 := by nlinarith [sq_nonneg t]
  rw [div_le_iff₀ hden0]
  have h1 : 72 * Real.log (2 * (m : ℝ)) * (1 + |t|) ^ (-(3 / 2 : ℝ)) * ((1 + |t|) ^ 2 / 8) ≤
      72 * Real.log (2 * (m : ℝ)) * (1 + |t|) ^ (-(3 / 2 : ℝ)) * (σ ^ 2 + t ^ 2) :=
    mul_le_mul_of_nonneg_left hden (mul_nonneg (mul_nonneg (by norm_num) hL0) hB0)
  have e2 : 72 * Real.log (2 * (m : ℝ)) * (1 + |t|) ^ (-(3 / 2 : ℝ)) * ((1 + |t|) ^ 2 / 8) =
      9 * (Real.log (2 * (m : ℝ)) * ((1 + |t|) ^ (-(3 / 2 : ℝ)) * (1 + |t|) ^ 2)) := by ring
  rw [e2, hpow] at h1
  linarith

/-- `(1 + |t|)^(-3/2)` è integrabile su ℝ. -/
theorem integrabile_potenza : Integrable (fun t : ℝ => (1 + |t|) ^ (-(3 / 2 : ℝ))) := by
  have h := integrable_one_add_norm (E := ℝ) (μ := volume) (r := 3 / 2)
    (by rw [Module.finrank_self]; norm_num)
  exact h

/-- Il maggiorante sulla retta verticale: integrabilità e integrale al più `C · log (2m)`. -/
theorem maggiorante_verticale (σ : ℝ) (hσ : 1 / 2 < σ) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 1 ≤ m →
      Integrable (fun t : ℝ => Real.log (8 * (m : ℝ) * (4 + |t|)) / (σ ^ 2 + t ^ 2)) ∧
      ∫ t : ℝ, Real.log (8 * (m : ℝ) * (4 + |t|)) / (σ ^ 2 + t ^ 2) ≤
        C * Real.log (2 * (m : ℝ)) := by
  have hG := integrabile_potenza
  have hG0 : 0 ≤ ∫ t : ℝ, (1 + |t|) ^ (-(3 / 2 : ℝ)) :=
    integral_nonneg fun t => Real.rpow_nonneg (by positivity) _
  refine ⟨72 * (∫ t : ℝ, (1 + |t|) ^ (-(3 / 2 : ℝ))) + 1, by linarith, ?_⟩
  intro m hm
  have hσ0 : 0 < σ := by linarith
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < (m : ℝ) := by linarith
  have hL0 : 0 ≤ Real.log (2 * (m : ℝ)) := Real.log_nonneg (by linarith)
  have hc1 : Continuous fun t : ℝ => 8 * (m : ℝ) * (4 + |t|) := by fun_prop
  have hc2 : Continuous fun t : ℝ => σ ^ 2 + t ^ 2 := by fun_prop
  have hpos1 : ∀ t : ℝ, (0 : ℝ) < 8 * (m : ℝ) * (4 + |t|) := fun t =>
    mul_pos (mul_pos (by norm_num) hm0) (by positivity)
  have hpos2 : ∀ t : ℝ, (0 : ℝ) < σ ^ 2 + t ^ 2 := fun t =>
    add_pos_of_pos_of_nonneg (pow_pos hσ0 2) (sq_nonneg t)
  have hcont : Continuous fun t : ℝ =>
      Real.log (8 * (m : ℝ) * (4 + |t|)) / (σ ^ 2 + t ^ 2) :=
    (hc1.log fun t => (hpos1 t).ne').div hc2 fun t => (hpos2 t).ne'
  have hnonneg : ∀ t : ℝ, 0 ≤ Real.log (8 * (m : ℝ) * (4 + |t|)) / (σ ^ 2 + t ^ 2) := by
    intro t
    have h0 := abs_nonneg t
    have h1 : (1 : ℝ) ≤ 8 * (m : ℝ) * (4 + |t|) := by nlinarith
    exact div_nonneg (Real.log_nonneg h1) (hpos2 t).le
  have hle : ∀ t : ℝ, Real.log (8 * (m : ℝ) * (4 + |t|)) / (σ ^ 2 + t ^ 2) ≤
      72 * Real.log (2 * (m : ℝ)) * (1 + |t|) ^ (-(3 / 2 : ℝ)) :=
    fun t => maggiorante_puntuale σ hσ m hm t
  have hmaj : Integrable fun t : ℝ =>
      72 * Real.log (2 * (m : ℝ)) * (1 + |t|) ^ (-(3 / 2 : ℝ)) := hG.const_mul _
  have hint : Integrable fun t : ℝ =>
      Real.log (8 * (m : ℝ) * (4 + |t|)) / (σ ^ 2 + t ^ 2) := by
    refine hmaj.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hnonneg t)]
    exact hle t
  refine ⟨hint, ?_⟩
  calc ∫ t : ℝ, Real.log (8 * (m : ℝ) * (4 + |t|)) / (σ ^ 2 + t ^ 2)
      ≤ ∫ t : ℝ, 72 * Real.log (2 * (m : ℝ)) * (1 + |t|) ^ (-(3 / 2 : ℝ)) :=
        integral_mono hint hmaj hle
    _ = 72 * Real.log (2 * (m : ℝ)) * ∫ t : ℝ, (1 + |t|) ^ (-(3 / 2 : ℝ)) :=
        integral_const_mul _ _
    _ ≤ (72 * (∫ t : ℝ, (1 + |t|) ^ (-(3 / 2 : ℝ))) + 1) * Real.log (2 * (m : ℝ)) := by
        nlinarith

end Korselt

#print axioms Korselt.maggiorante_puntuale
#print axioms Korselt.integrabile_potenza
#print axioms Korselt.maggiorante_verticale
