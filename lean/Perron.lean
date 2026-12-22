module

public import Pieces

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Korselt.Analytic
open Complex MeasureTheory DirichletCharacter

theorem perron_series {f : ℕ → ℂ} (hf : LSeriesSummable f 2) {x : ℝ} (hx : 0 < x) :
    (1 / (2 * Real.pi)) • (∫ t : ℝ, LSeries f (line 2 t) * (x:ℂ) ^ line 2 t / (line 2 t)^2) =
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n * ((Real.log (x / n) : ℝ) : ℂ) := by
  have he (t : ℝ) : LSeries f (line 2 t) * (x:ℂ) ^ line 2 t / (line 2 t)^2 =
       ∑' n, piece f x n t := by
    simp only [piece, LSeries, tsum_div_const, tsum_mul_right]
  simp_rw [he]
  rw [← integral_tsum_of_summable_integral_norm (piece_integrable f hx) (piece_summable hf hx),
      tsum_eq_sum (s := Finset.Icc 1 ⌊x⌋₊), Finset.smul_sum]
  · refine Finset.sum_congr rfl fun n h => ?_
    obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp h
    have hn : 0 < n := hl
    have hx' : (n:ℝ) ≤ x := (Nat.le_floor_iff hx.le).mp hu
    rw [piece_integral f hx hn, max_eq_right (Real.log_nonneg
      ((one_le_div (by positivity : 0 < (n:ℝ))).mpr hx'))]
  · intro n hn
    rcases n.eq_zero_or_pos with hz|hp
    · simp [hz, piece]
    have hn' : ¬ (n:ℝ) ≤ x :=
      fun h => hn (Finset.mem_Icc.mpr ⟨hp, Nat.le_floor h⟩)
    have h := piece_integral f hx hp
    rw [max_eq_left (Real.log_nonpos (by positivity)
      ((div_le_one (by positivity : 0 < (n:ℝ))).mpr (le_of_not_ge hn'))),
      ofReal_zero, mul_zero] at h
    exact (smul_eq_zero.mp h).resolve_left (by positivity)

variable {m : ℕ} [NeZero m]

def meromorphicWeight (χ : DirichletCharacter ℂ m) (x : ℝ) (s : ℂ) : ℂ :=
  (-deriv (LFunction χ) s / LFunction χ s) * (x:ℂ)^s / s^2

theorem perron_character (χ : DirichletCharacter ℂ m) {x : ℝ} (hx : 0 < x) :
    (1 / (2 * Real.pi)) • (∫ t : ℝ, meromorphicWeight χ x (line 2 t)) =
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ (n : ZMod m) *
          ((Real.log (x / n) : ℝ) : ℂ) := by
  have h := perron_series (LSeriesSummable_twist_vonMangoldt χ
    (by norm_num : 1 < (2:ℂ).re)) hx
  refine Eq.trans ?_ (h.trans ?_)
  · congr 1
    apply integral_congr_ae
    filter_upwards with t
    have ht : 1 < (line 2 t).re := by simp
    rw [meromorphicWeight, deriv_LFunction_eq_deriv_LSeries χ ht, LFunction_eq_LSeries χ ht,
      LSeries_twist_vonMangoldt_eq χ ht]
  · refine Finset.sum_congr rfl fun n _ => ?_
    change (χ (n : ZMod m) * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) * _ = _
    rw [mul_comm (χ (n : ZMod m))]

#print axioms perron_series
#print axioms perron_character
end Korselt.Analytic
