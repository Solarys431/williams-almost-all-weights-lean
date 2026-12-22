module

public import Mathlib

@[expose] public section

set_option autoImplicit false

/-!
# Pruning: gli incroci fra caratteri e bit di parità (prima disuguaglianza del Lemma prune, §4)

Righe `ψ ∈ C`, `j = #C`. Ogni riga ha un carattere esterno `χ ψ` (in pratica un carattere di Dirichlet
modulo `M`, nullo sui non invertibili) e un segno `ζ ψ = ±1`, il valore sul bit di parità. Con
`S(p) = ∑_ψ χ_ψ(p) ζ_ψ` e pesi `w`:

* `prima_cs`: se ogni riga ha parte reale media `≥ 1 − δ` su `T ⊆ I` e `w ≥ 1` su `T`,
  allora `|T|·j²·(1−δ)² ≤ ∑_{p∈I} w_p |S(p)|²`;
* `espansione`: se `ψ ↦ (χ_ψ, ζ_ψ)` è iniettiva, `|χ| ≤ 1` e gli incroci con caratteri esterni
  **diversi** sono `≤ E`, allora `∑_{p∈I} w_p |S(p)|² ≤ 2·j·W + j²·E`, con `W = ∑_{p∈I} w_p`.
  Le coppie con lo stesso carattere esterno e segni opposti (il segno puro) sono limitate in modo
  banale, mai con `E`: per ogni riga sono al più due (`due_al_piu`);
* `limite_righe`: `j·(|T|(1−δ)² − E) ≤ 2W`;
* `peso_banda`: per `I ⊆ (2Y, 3Y]` e `w_p = log p / log 2Y`, `W ≤ 2Y` (nessuna perdita logaritmica)
  e `w ≥ 1` sulla banda;
* `somma_reale`: da `χ_ψ(p)ζ_ψ = e^{2πi t}` e distanza media `≤ r` si ha `δ = 2πr`;
* `incroci_dirichlet`: il ponte coi caratteri di Dirichlet; l'ipotesi è solo sui caratteri `ϕ ≠ 1`;
* `prune_prima`: limite finale `j·N ≤ 64·Y` con `N/2 ≤ |T|`, `2πr ≤ 1/2`, `E ≤ N/16`.

Opus 5.5, 22 dicembre 2026.
-/

noncomputable section
namespace Korselt.Almost.Incroci

open Finset Real
open scoped Classical ComplexConjugate

/-! ## Parte reale e distanza dall'intero più vicino -/

theorem uno_meno_cos (x : ℝ) : 1 - Real.cos x ≤ |x| := by
  rcases le_or_gt |x| 2 with h | h
  · have h1 := Real.one_sub_sq_div_two_le_cos (x := x)
    have h2 : x ^ 2 / 2 ≤ |x| := by
      have hx : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
      rw [hx]
      nlinarith [abs_nonneg x]
    linarith
  · have := Real.neg_one_le_cos x
    linarith

theorem re_exp_ge (t : ℝ) :
    1 - 2 * π * |t - round t| ≤ (Complex.exp (↑(2 * π * t) * Complex.I)).re := by
  rw [Complex.exp_ofReal_mul_I_re]
  have hper : Real.cos (2 * π * t) = Real.cos (2 * π * (t - round t)) := by
    have e : 2 * π * t = 2 * π * (t - round t) + (round t : ℤ) * (2 * π) := by ring
    rw [e, Real.cos_add_int_mul_two_pi]
  rw [hper]
  have h := uno_meno_cos (2 * π * (t - round t))
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at h
  linarith

/-- Da valori `e^{2πi t_p}` con distanza media `≤ r` alla parte reale: `|T|(1 − 2πr) ≤ ∑ Re`. -/
theorem somma_reale (T : Finset ℕ) (v : ℕ → ℂ) (t : ℕ → ℝ) (r : ℝ)
    (hval : ∀ p ∈ T, v p = Complex.exp (↑(2 * π * t p) * Complex.I))
    (hd : ∑ p ∈ T, |t p - round (t p)| ≤ r * T.card) :
    (T.card : ℝ) * (1 - 2 * π * r) ≤ ∑ p ∈ T, (v p).re := by
  have hsum : ∑ p ∈ T, (1 - 2 * π * |t p - round (t p)|) =
      (T.card : ℝ) - 2 * π * ∑ p ∈ T, |t p - round (t p)| := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, mul_sum]
  have hle : ∑ p ∈ T, (1 - 2 * π * |t p - round (t p)|) ≤ ∑ p ∈ T, (v p).re := by
    refine sum_le_sum fun p hp => ?_
    rw [hval p hp]
    exact re_exp_ge (t p)
  have hπ : 0 < 2 * π := by positivity
  have h2 : 2 * π * ∑ p ∈ T, |t p - round (t p)| ≤ 2 * π * (r * T.card) :=
    mul_le_mul_of_nonneg_left hd hπ.le
  nlinarith

/-! ## Cauchy–Schwarz sulle righe -/

variable {ι : Type*}

/-- La somma delle righe. -/
def S (C : Finset ι) (χ : ι → ℕ → ℂ) (ζ : ι → ℝ) (p : ℕ) : ℂ := ∑ ψ ∈ C, χ ψ p * (ζ ψ : ℂ)

theorem prima_cs (C : Finset ι) (I T : Finset ℕ) (w : ℕ → ℝ) (χ : ι → ℕ → ℂ) (ζ : ι → ℝ)
    (δ : ℝ) (hδ : δ ≤ 1) (hTI : T ⊆ I) (hw0 : ∀ p ∈ I, 0 ≤ w p) (hw1 : ∀ p ∈ T, 1 ≤ w p)
    (hreal : ∀ ψ ∈ C, (T.card : ℝ) * (1 - δ) ≤ ∑ p ∈ T, (χ ψ p * (ζ ψ : ℂ)).re) :
    (T.card : ℝ) * (C.card : ℝ) ^ 2 * (1 - δ) ^ 2 ≤
      ∑ p ∈ I, w p * ‖S C χ ζ p‖ ^ 2 := by
  set X := ∑ p ∈ I, w p * ‖S C χ ζ p‖ ^ 2 with hX
  have hX0 : 0 ≤ X := sum_nonneg fun p hp => mul_nonneg (hw0 p hp) (sq_nonneg _)
  -- la somma delle parti reali su T
  have hA : (C.card : ℝ) * ((T.card : ℝ) * (1 - δ)) ≤ ∑ p ∈ T, (S C χ ζ p).re := by
    have e : ∑ p ∈ T, (S C χ ζ p).re = ∑ ψ ∈ C, ∑ p ∈ T, (χ ψ p * (ζ ψ : ℂ)).re := by
      unfold S
      simp_rw [Complex.re_sum]
      exact sum_comm
    rw [e]
    calc (C.card : ℝ) * ((T.card : ℝ) * (1 - δ)) = ∑ _ψ ∈ C, (T.card : ℝ) * (1 - δ) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ ψ ∈ C, ∑ p ∈ T, (χ ψ p * (ζ ψ : ℂ)).re := sum_le_sum hreal
  have hB : ∑ p ∈ T, (S C χ ζ p).re ≤ ∑ p ∈ T, ‖S C χ ζ p‖ :=
    sum_le_sum fun p _ => Complex.re_le_norm _
  have hpos : 0 ≤ (C.card : ℝ) * ((T.card : ℝ) * (1 - δ)) := by
    have : 0 ≤ 1 - δ := by linarith
    positivity
  have hCS : (∑ p ∈ T, ‖S C χ ζ p‖) ^ 2 ≤ (T.card : ℝ) * ∑ p ∈ T, ‖S C χ ζ p‖ ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have hW : ∑ p ∈ T, ‖S C χ ζ p‖ ^ 2 ≤ X := by
    calc ∑ p ∈ T, ‖S C χ ζ p‖ ^ 2 ≤ ∑ p ∈ T, w p * ‖S C χ ζ p‖ ^ 2 :=
          sum_le_sum fun p hp => le_mul_of_one_le_left (sq_nonneg _) (hw1 p hp)
      _ ≤ X := sum_le_sum_of_subset_of_nonneg hTI fun p hp _ =>
          mul_nonneg (hw0 p hp) (sq_nonneg _)
  have hsq : ((C.card : ℝ) * ((T.card : ℝ) * (1 - δ))) ^ 2 ≤ (T.card : ℝ) * X := by
    calc ((C.card : ℝ) * ((T.card : ℝ) * (1 - δ))) ^ 2 ≤ (∑ p ∈ T, ‖S C χ ζ p‖) ^ 2 :=
          pow_le_pow_left₀ hpos (hA.trans hB) 2
      _ ≤ (T.card : ℝ) * ∑ p ∈ T, ‖S C χ ζ p‖ ^ 2 := hCS
      _ ≤ (T.card : ℝ) * X := mul_le_mul_of_nonneg_left hW (Nat.cast_nonneg _)
  rcases Nat.eq_zero_or_pos T.card with h0 | h0
  · rw [h0]
    simpa using hX0
  · have hT : (0 : ℝ) < T.card := by exact_mod_cast h0
    have e2 : ((C.card : ℝ) * ((T.card : ℝ) * (1 - δ))) ^ 2 =
        (T.card : ℝ) * ((T.card : ℝ) * (C.card : ℝ) ^ 2 * (1 - δ) ^ 2) := by ring
    rw [e2] at hsq
    exact le_of_mul_le_mul_left hsq hT

/-! ## L'espansione del quadrato -/

/-- L'incrocio fra due righe. -/
def G (I : Finset ℕ) (w : ℕ → ℝ) (χ : ι → ℕ → ℂ) (ψ ψ' : ι) : ℂ :=
  ∑ p ∈ I, (w p : ℂ) * (χ ψ p * conj (χ ψ' p))

theorem quadrato_espanso (C : Finset ι) (I : Finset ℕ) (w : ℕ → ℝ) (χ : ι → ℕ → ℂ) (ζ : ι → ℝ) :
    ((∑ p ∈ I, w p * ‖S C χ ζ p‖ ^ 2 : ℝ) : ℂ) =
      ∑ ψ ∈ C, ∑ ψ' ∈ C, ((ζ ψ * ζ ψ' : ℝ) : ℂ) * G I w χ ψ ψ' := by
  have hp : ∀ p, ((w p * ‖S C χ ζ p‖ ^ 2 : ℝ) : ℂ) =
      ∑ ψ ∈ C, ∑ ψ' ∈ C, ((ζ ψ * ζ ψ' : ℝ) : ℂ) * ((w p : ℂ) * (χ ψ p * conj (χ ψ' p))) := by
    intro p
    push_cast
    rw [← Complex.mul_conj', S, map_sum, sum_mul_sum, mul_sum]
    refine sum_congr rfl fun ψ _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun ψ' _ => ?_
    rw [map_mul, Complex.conj_ofReal]
    ring
  rw [Complex.ofReal_sum]
  simp_rw [hp]
  unfold G
  rw [sum_comm]
  refine sum_congr rfl fun ψ _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun ψ' _ => ?_
  rw [mul_sum]

/-- Per ogni riga, al più due righe hanno lo stesso carattere esterno: i due segni. -/
theorem due_al_piu (C : Finset ι) (χ : ι → ℕ → ℂ) (ζ : ι → ℝ)
    (hζ : ∀ ψ ∈ C, ζ ψ = 1 ∨ ζ ψ = -1)
    (hinj : ∀ ψ ∈ C, ∀ ψ' ∈ C, χ ψ = χ ψ' → ζ ψ = ζ ψ' → ψ = ψ') (ψ : ι) :
    (C.filter (fun ψ' => χ ψ' = χ ψ)).card ≤ 2 := by
  have h := card_le_card_of_injOn (s := C.filter (fun ψ' => χ ψ' = χ ψ))
    (t := ({1, -1} : Finset ℝ)) ζ ?_ ?_
  · exact h.trans (card_le_two)
  · intro ψ' hψ'
    have hm := (mem_filter.mp hψ').1
    rcases hζ ψ' hm with h1 | h1 <;> simp [h1]
  · intro a ha b hb hab
    have ha' := mem_filter.mp ha
    have hb' := mem_filter.mp hb
    exact hinj a ha'.1 b hb'.1 (ha'.2.trans hb'.2.symm) hab

theorem incrocio_banale (I : Finset ℕ) (w : ℕ → ℝ) (χ : ι → ℕ → ℂ) (ψ ψ' : ι)
    (hw0 : ∀ p ∈ I, 0 ≤ w p) (h1 : ∀ p ∈ I, ‖χ ψ p‖ ≤ 1) (h2 : ∀ p ∈ I, ‖χ ψ' p‖ ≤ 1) :
    ‖G I w χ ψ ψ'‖ ≤ ∑ p ∈ I, w p := by
  unfold G
  refine (norm_sum_le _ _).trans (sum_le_sum fun p hp => ?_)
  rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (hw0 p hp)]
  have := mul_le_mul (h1 p hp) (h2 p hp) (norm_nonneg _) zero_le_one
  rw [one_mul] at this
  calc w p * (‖χ ψ p‖ * ‖χ ψ' p‖) ≤ w p * 1 := mul_le_mul_of_nonneg_left this (hw0 p hp)
    _ = w p := mul_one _

theorem espansione (C : Finset ι) (I : Finset ℕ) (w : ℕ → ℝ) (χ : ι → ℕ → ℂ) (ζ : ι → ℝ)
    (hζ : ∀ ψ ∈ C, ζ ψ = 1 ∨ ζ ψ = -1)
    (hinj : ∀ ψ ∈ C, ∀ ψ' ∈ C, χ ψ = χ ψ' → ζ ψ = ζ ψ' → ψ = ψ')
    (hw0 : ∀ p ∈ I, 0 ≤ w p) (hχ : ∀ ψ ∈ C, ∀ p ∈ I, ‖χ ψ p‖ ≤ 1)
    (E : ℝ) (hE0 : 0 ≤ E)
    (hE : ∀ ψ ∈ C, ∀ ψ' ∈ C, χ ψ ≠ χ ψ' → ‖G I w χ ψ ψ'‖ ≤ E) :
    ∑ p ∈ I, w p * ‖S C χ ζ p‖ ^ 2 ≤
      2 * (C.card : ℝ) * (∑ p ∈ I, w p) + (C.card : ℝ) ^ 2 * E := by
  set W := ∑ p ∈ I, w p with hWdef
  have hW0 : 0 ≤ W := sum_nonneg hw0
  set X := ∑ p ∈ I, w p * ‖S C χ ζ p‖ ^ 2 with hX
  have h1 : X ≤ ‖((X : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact le_abs_self X
  rw [hX, quadrato_espanso] at h1
  have hζn : ∀ ψ ∈ C, ∀ ψ' ∈ C, ‖((ζ ψ * ζ ψ' : ℝ) : ℂ)‖ = 1 := by
    intro ψ hψ ψ' hψ'
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
    rcases hζ ψ hψ with a | a <;> rcases hζ ψ' hψ' with b | b <;> simp [a, b]
  have h2 : ‖∑ ψ ∈ C, ∑ ψ' ∈ C, ((ζ ψ * ζ ψ' : ℝ) : ℂ) * G I w χ ψ ψ'‖ ≤
      ∑ ψ ∈ C, ∑ ψ' ∈ C, ‖G I w χ ψ ψ'‖ := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun ψ hψ => ?_)
    refine (norm_sum_le _ _).trans (sum_le_sum fun ψ' hψ' => ?_)
    rw [norm_mul, hζn ψ hψ ψ' hψ', one_mul]
  have h3 : ∀ ψ ∈ C, ∑ ψ' ∈ C, ‖G I w χ ψ ψ'‖ ≤ 2 * W + (C.card : ℝ) * E := by
    intro ψ hψ
    rw [← sum_filter_add_sum_filter_not C (fun ψ' => χ ψ' = χ ψ)]
    have hd : ∑ ψ' ∈ C.filter (fun ψ' => χ ψ' = χ ψ), ‖G I w χ ψ ψ'‖ ≤ 2 * W := by
      calc ∑ ψ' ∈ C.filter (fun ψ' => χ ψ' = χ ψ), ‖G I w χ ψ ψ'‖
          ≤ ∑ _ψ' ∈ C.filter (fun ψ' => χ ψ' = χ ψ), W :=
            sum_le_sum fun ψ' hψ' => incrocio_banale I w χ ψ ψ' hw0 (hχ ψ hψ)
              (hχ ψ' (mem_filter.mp hψ').1)
        _ = ((C.filter (fun ψ' => χ ψ' = χ ψ)).card : ℝ) * W := by rw [sum_const, nsmul_eq_mul]
        _ ≤ 2 * W := by
            apply mul_le_mul_of_nonneg_right _ hW0
            exact_mod_cast due_al_piu C χ ζ hζ hinj ψ
    have ho : ∑ ψ' ∈ C.filter (fun ψ' => ¬ χ ψ' = χ ψ), ‖G I w χ ψ ψ'‖ ≤ (C.card : ℝ) * E := by
      calc ∑ ψ' ∈ C.filter (fun ψ' => ¬ χ ψ' = χ ψ), ‖G I w χ ψ ψ'‖
          ≤ ∑ _ψ' ∈ C.filter (fun ψ' => ¬ χ ψ' = χ ψ), E := by
            refine sum_le_sum fun ψ' hψ' => ?_
            have hm := mem_filter.mp hψ'
            exact hE ψ hψ ψ' hm.1 (fun h => hm.2 h.symm)
        _ = ((C.filter (fun ψ' => ¬ χ ψ' = χ ψ)).card : ℝ) * E := by rw [sum_const, nsmul_eq_mul]
        _ ≤ (C.card : ℝ) * E := by
            apply mul_le_mul_of_nonneg_right _ hE0
            exact_mod_cast card_filter_le _ _
    linarith
  have h4 : ∑ ψ ∈ C, ∑ ψ' ∈ C, ‖G I w χ ψ ψ'‖ ≤
      ∑ _ψ ∈ C, (2 * W + (C.card : ℝ) * E) := sum_le_sum h3
  rw [sum_const, nsmul_eq_mul] at h4
  have e : (C.card : ℝ) * (2 * W + (C.card : ℝ) * E) = 2 * (C.card : ℝ) * W + (C.card : ℝ) ^ 2 * E := by
    ring
  linarith

/-- **La prima disuguaglianza del Lemma prune.** `|T|·j²·(1−δ)² ≤ 2·j·W + j²·E`. -/
theorem prima_disuguaglianza (C : Finset ι) (I T : Finset ℕ) (w : ℕ → ℝ) (χ : ι → ℕ → ℂ)
    (ζ : ι → ℝ) (δ : ℝ) (hδ : δ ≤ 1) (hTI : T ⊆ I) (hw0 : ∀ p ∈ I, 0 ≤ w p)
    (hw1 : ∀ p ∈ T, 1 ≤ w p)
    (hreal : ∀ ψ ∈ C, (T.card : ℝ) * (1 - δ) ≤ ∑ p ∈ T, (χ ψ p * (ζ ψ : ℂ)).re)
    (hζ : ∀ ψ ∈ C, ζ ψ = 1 ∨ ζ ψ = -1)
    (hinj : ∀ ψ ∈ C, ∀ ψ' ∈ C, χ ψ = χ ψ' → ζ ψ = ζ ψ' → ψ = ψ')
    (hχ : ∀ ψ ∈ C, ∀ p ∈ I, ‖χ ψ p‖ ≤ 1) (E : ℝ) (hE0 : 0 ≤ E)
    (hE : ∀ ψ ∈ C, ∀ ψ' ∈ C, χ ψ ≠ χ ψ' → ‖G I w χ ψ ψ'‖ ≤ E) :
    (T.card : ℝ) * (C.card : ℝ) ^ 2 * (1 - δ) ^ 2 ≤
      2 * (C.card : ℝ) * (∑ p ∈ I, w p) + (C.card : ℝ) ^ 2 * E :=
  (prima_cs C I T w χ ζ δ hδ hTI hw0 hw1 hreal).trans
    (espansione C I w χ ζ hζ hinj hw0 hχ E hE0 hE)

/-- Dalla disuguaglianza al numero delle righe: `j·(|T|(1−δ)² − E) ≤ 2W`. -/
theorem limite_righe {j t δ W E : ℝ} (hj : 0 ≤ j) (hW : 0 ≤ W)
    (h : t * j ^ 2 * (1 - δ) ^ 2 ≤ 2 * j * W + j ^ 2 * E) :
    j * (t * (1 - δ) ^ 2 - E) ≤ 2 * W := by
  rcases hj.lt_or_eq with hj | hj
  · have h' : j * (j * (t * (1 - δ) ^ 2 - E)) ≤ j * (2 * W) := by nlinarith
    exact le_of_mul_le_mul_left h' hj
  · rw [← hj]
    linarith

/-! ## I pesi della banda -/

/-- Sulla banda `(2Y, 3Y]` i pesi `log p / log 2Y` sono `≥ 1` e la loro somma è `≤ 2Y`. -/
theorem peso_banda {Y : ℕ} (hY : 1 ≤ Y) (I : Finset ℕ) (hI : I ⊆ Ioc (2 * Y) (3 * Y)) :
    (∀ p ∈ I, 1 ≤ Real.log p / Real.log (2 * Y)) ∧
      ∑ p ∈ I, Real.log p / Real.log (2 * Y) ≤ 2 * Y := by
  have hY1 : (1 : ℝ) ≤ Y := by exact_mod_cast hY
  have hl : 0 < Real.log (2 * (Y : ℝ)) := Real.log_pos (by linarith)
  have hband : ∀ p ∈ I, (2 * (Y : ℝ)) < p ∧ (p : ℝ) ≤ 3 * Y := by
    intro p hp
    obtain ⟨a, b⟩ := mem_Ioc.mp (hI hp)
    exact ⟨by exact_mod_cast a, by exact_mod_cast b⟩
  refine ⟨fun p hp => ?_, ?_⟩
  · rw [le_div_iff₀ hl, one_mul]
    exact Real.log_le_log (by linarith) (hband p hp).1.le
  · have hterm : ∀ p ∈ I, Real.log p / Real.log (2 * Y) ≤ 2 := by
      intro p hp
      rw [div_le_iff₀ hl]
      have h3 : Real.log p ≤ Real.log (3 * (Y : ℝ)) :=
        Real.log_le_log (by linarith [(hband p hp).1]) (hband p hp).2
      have h4 : Real.log (3 * (Y : ℝ)) ≤ Real.log ((2 * (Y : ℝ)) ^ 2) :=
        Real.log_le_log (by linarith) (by nlinarith)
      rw [Real.log_pow] at h4
      push_cast at h4
      linarith
    have hcard : (I.card : ℝ) ≤ Y := by
      have := card_le_card hI
      rw [Nat.card_Ioc] at this
      have h' : I.card ≤ Y := by omega
      exact_mod_cast h'
    calc ∑ p ∈ I, Real.log p / Real.log (2 * Y) ≤ ∑ _p ∈ I, (2 : ℝ) := sum_le_sum hterm
      _ = (I.card : ℝ) * 2 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ 2 * Y := by linarith

/-! ## Il ponte coi caratteri di Dirichlet -/

theorem incrocio_dirichlet {M : ℕ} [NeZero M] (φ φ' : DirichletCharacter ℂ M) (p : ℕ) :
    φ p * conj (φ' p) = (φ * φ'⁻¹) p := by
  rw [MulChar.coeToFun_mul, Pi.mul_apply, ← MulChar.star_apply' φ' (p : ZMod M)]
  rfl

theorem ext_naturali {M : ℕ} [NeZero M] {φ φ' : DirichletCharacter ℂ M}
    (h : (fun p : ℕ => φ p) = (fun p : ℕ => φ' p)) : φ = φ' := by
  refine MulChar.ext fun a => ?_
  have := congrFun h (a : ZMod M).val
  simpa [ZMod.natCast_zmod_val] using this

/-- Le ipotesi sugli incroci seguono da limiti sui soli caratteri **non principali**. -/
theorem incroci_dirichlet {M : ℕ} [NeZero M] (C : Finset ι) (I : Finset ℕ) (w : ℕ → ℝ)
    (φ : ι → DirichletCharacter ℂ M) (E : ℝ)
    (hφ : ∀ ϕ : DirichletCharacter ℂ M, ϕ ≠ 1 → ‖∑ p ∈ I, (w p : ℂ) * ϕ p‖ ≤ E) :
    ∀ ψ ∈ C, ∀ ψ' ∈ C, (fun p : ℕ => φ ψ p) ≠ (fun p : ℕ => φ ψ' p) →
      ‖G I w (fun ψ p => φ ψ p) ψ ψ'‖ ≤ E := by
  intro ψ _ ψ' _ hne
  have hne' : φ ψ * (φ ψ')⁻¹ ≠ 1 := by
    intro h
    exact hne (congrArg (fun ϕ : DirichletCharacter ℂ M => fun p : ℕ => ϕ p) (mul_inv_eq_one.mp h))
  have e : G I w (fun ψ p => φ ψ p) ψ ψ' = ∑ p ∈ I, (w p : ℂ) * (φ ψ * (φ ψ')⁻¹) p := by
    unfold G
    refine sum_congr rfl fun p _ => ?_
    rw [incrocio_dirichlet]
  rw [e]
  exact hφ _ hne'

/-! ## Il limite finale -/

/-- **Il limite finale di cardinalità.** Righe `ψ ∈ C` date da caratteri di Dirichlet `φ ψ` modulo `M`
e segni `ζ ψ = ±1`, con `ψ ↦ (φ ψ, ζ ψ)` iniettiva. Ogni riga ha valori `e^{2πi t}` su `T` con
distanza media `≤ r`, e `2πr ≤ 1/2`. Banda `I ⊆ (2Y, 3Y]`, `T ⊆ I`, `N/2 ≤ |T|`, pesi `log p / log 2Y`,
e caratteri non principali `≤ E ≤ N/16` sulla banda. Allora `#C · N ≤ 64·Y`. -/
theorem prune_prima {M : ℕ} [NeZero M] {Y : ℕ} (hY : 1 ≤ Y) (C : Finset ι) (I T : Finset ℕ)
    (hI : I ⊆ Ioc (2 * Y) (3 * Y)) (hTI : T ⊆ I)
    (φ : ι → DirichletCharacter ℂ M) (ζ : ι → ℝ) (hζ : ∀ ψ ∈ C, ζ ψ = 1 ∨ ζ ψ = -1)
    (hinj : ∀ ψ ∈ C, ∀ ψ' ∈ C, φ ψ = φ ψ' → ζ ψ = ζ ψ' → ψ = ψ')
    (t : ι → ℕ → ℝ) (r : ℝ) (hr : 2 * π * r ≤ 1 / 2)
    (hval : ∀ ψ ∈ C, ∀ p ∈ T, φ ψ p * (ζ ψ : ℂ) = Complex.exp (↑(2 * π * t ψ p) * Complex.I))
    (hd : ∀ ψ ∈ C, ∑ p ∈ T, |t ψ p - round (t ψ p)| ≤ r * T.card)
    (N E : ℝ) (hN : N / 2 ≤ T.card) (hE0 : 0 ≤ E) (hEN : E ≤ N / 16)
    (hφ : ∀ ϕ : DirichletCharacter ℂ M, ϕ ≠ 1 →
      ‖∑ p ∈ I, ((Real.log p / Real.log (2 * Y) : ℝ) : ℂ) * ϕ p‖ ≤ E) :
    (C.card : ℝ) * N ≤ 64 * Y := by
  set w : ℕ → ℝ := fun p => Real.log p / Real.log (2 * Y) with hw
  set χ : ι → ℕ → ℂ := fun ψ p => φ ψ p with hχdef
  obtain ⟨hw1I, hWle⟩ := peso_banda hY I hI
  have hw0 : ∀ p ∈ I, 0 ≤ w p := fun p hp => le_trans zero_le_one (hw1I p hp)
  have hw1 : ∀ p ∈ T, 1 ≤ w p := fun p hp => hw1I p (hTI hp)
  have hreal : ∀ ψ ∈ C, (T.card : ℝ) * (1 - 2 * π * r) ≤ ∑ p ∈ T, (χ ψ p * (ζ ψ : ℂ)).re :=
    fun ψ hψ => somma_reale T (fun p => χ ψ p * (ζ ψ : ℂ)) (t ψ) r (hval ψ hψ) (hd ψ hψ)
  have hinj' : ∀ ψ ∈ C, ∀ ψ' ∈ C, χ ψ = χ ψ' → ζ ψ = ζ ψ' → ψ = ψ' :=
    fun ψ hψ ψ' hψ' h1 h2 => hinj ψ hψ ψ' hψ' (ext_naturali h1) h2
  have hχ : ∀ ψ ∈ C, ∀ p ∈ I, ‖χ ψ p‖ ≤ 1 := fun ψ _ p _ => DirichletCharacter.norm_le_one _ _
  have hE := incroci_dirichlet C I w φ E hφ
  have hmain := prima_disuguaglianza C I T w χ ζ (2 * π * r) (by linarith) hTI hw0 hw1 hreal hζ
    hinj' hχ E hE0 hE
  have hW0 : 0 ≤ ∑ p ∈ I, w p := sum_nonneg hw0
  have hlim := limite_righe (Nat.cast_nonneg C.card) hW0 hmain
  -- (1 − 2πr)² ≥ 1/4
  have hq : (1 : ℝ) / 4 ≤ (1 - 2 * π * r) ^ 2 := by nlinarith
  have hT0 : (0 : ℝ) ≤ T.card := Nat.cast_nonneg _
  have hN0 : 0 ≤ N := by linarith
  have hbase : N / 16 ≤ (T.card : ℝ) * (1 - 2 * π * r) ^ 2 - E := by nlinarith
  have hj0 : (0 : ℝ) ≤ C.card := Nat.cast_nonneg _
  have h1 : (C.card : ℝ) * (N / 16) ≤ (C.card : ℝ) * ((T.card : ℝ) * (1 - 2 * π * r) ^ 2 - E) :=
    mul_le_mul_of_nonneg_left hbase hj0
  have hWY : ∑ p ∈ I, w p ≤ 2 * Y := hWle
  nlinarith

end Korselt.Almost.Incroci

#print axioms Korselt.Almost.Incroci.prune_prima
#print axioms Korselt.Almost.Incroci.prima_disuguaglianza
