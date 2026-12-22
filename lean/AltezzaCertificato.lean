module

public import SpectralWindow

@[expose] public section

set_option autoImplicit false

/-!
# Il vincolo di altezza del certificato di P2 (campo `height` di `Spectral`)

Con `Y = scale τ X` e `u = high τ Y`, il campo `height` chiede `q·(3Y)^u ≤ X`. Qui lo si dimostra
definitivamente in `X`, uniformemente nel primo ausiliario `q`, senza ipotesi analitiche:

* `altezza_base`: per `0 < τ ≤ 1`, se `log q ≤ Y^τ`;
* `altezza`: per `θ ≤ τ`, se `log q ≤ Y^θ` (il caso chiesto, `0 < θ < τ < 1`);
* `altezza_crt`: per `θ < τ` e ogni costante `C`, se `log q ≤ C·Y^θ·log Y`, cioè la stima
  `log p₀ = O_θ(Y^θ log Y)` della nota (Lemma crt): la potenza `Y^(τ−θ)` assorbe `C·log Y`.

Il conto: `Y^τ ≤ u(X) = τ log X / log log X` e `log Y ≤ (1/τ) log u(X) ≤ (1/τ)(L − log L)`, con
`L = log log X`, danno `Y^τ log Y ≤ log X − (log X / L)·log L`; il resto di `log q + u·log(3Y)` è al più
`7·Y^τ ≤ 7·log X / L`, e `log L ≥ 7` definitivamente.

Opus 5.5, 22 dicembre 2026.
-/

noncomputable section
namespace Korselt.Almost.Altezza

open Filter Real Korselt.Almost

/-- `log y + 2 ≤ y^r` definitivamente, per `r > 0`. -/
theorem log_add_due_le {r : ℝ} (hr : 0 < r) :
    ∀ᶠ y : ℝ in atTop, Real.log y + 2 ≤ y ^ r := by
  have hb := (isLittleO_log_rpow_atTop hr).bound (by norm_num : (0 : ℝ) < 1 / 2)
  have ht : Tendsto (fun y : ℝ => y ^ r) atTop atTop := tendsto_rpow_atTop hr
  filter_upwards [hb, ht.eventually_ge_atTop 4, eventually_ge_atTop 1] with y h1 h2 hy
  have hl : 0 ≤ Real.log y := Real.log_nonneg hy
  have hp : 0 ≤ y ^ r := Real.rpow_nonneg (by linarith) _
  rw [Real.norm_of_nonneg hl, Real.norm_of_nonneg hp] at h1
  linarith

/-- `C·y^θ·log y ≤ y^τ` definitivamente, per `θ < τ` e ogni costante `C`. -/
theorem crt_le {θ τ C : ℝ} (hθτ : θ < τ) :
    ∀ᶠ y : ℝ in atTop, C * y ^ θ * Real.log y ≤ y ^ τ := by
  have hr : 0 < τ - θ := by linarith
  have hC1 : 0 < |C| + 1 := by positivity
  have hb := (isLittleO_log_rpow_atTop hr).bound (one_div_pos.mpr hC1)
  filter_upwards [hb, eventually_ge_atTop 1] with y h1 hy
  have hy0 : 0 < y := by linarith
  have hl : 0 ≤ Real.log y := Real.log_nonneg hy
  have hp : 0 ≤ y ^ (τ - θ) := Real.rpow_nonneg hy0.le _
  have hθ : 0 ≤ y ^ θ := Real.rpow_nonneg hy0.le _
  rw [Real.norm_of_nonneg hl, Real.norm_of_nonneg hp] at h1
  have hsplit : y ^ τ = y ^ θ * y ^ (τ - θ) := by
    rw [← Real.rpow_add hy0]
    congr 1
    ring
  have h2 : (|C| + 1) * Real.log y ≤ y ^ (τ - θ) := by
    have h := mul_le_mul_of_nonneg_left h1 hC1.le
    have he : (|C| + 1) * (1 / (|C| + 1) * y ^ (τ - θ)) = y ^ (τ - θ) := by
      field_simp
    linarith
  have h3 : C * Real.log y ≤ y ^ (τ - θ) := by
    have h4 : C * Real.log y ≤ |C| * Real.log y := mul_le_mul_of_nonneg_right (le_abs_self C) hl
    nlinarith
  calc C * y ^ θ * Real.log y = y ^ θ * (C * Real.log y) := by ring
    _ ≤ y ^ θ * y ^ (τ - θ) := mul_le_mul_of_nonneg_left h3 hθ
    _ = y ^ τ := hsplit.symm

/-- **Il vincolo di altezza, forma base.** Per `0 < τ ≤ 1`, definitivamente in `X`, per ogni `q` con
`log q ≤ Y^τ`, dove `Y = scale τ X`: `q·(3Y)^(high τ Y) ≤ X`. -/
theorem altezza_base {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) :
    ∀ᶠ X : ℕ in atTop, ∀ q : ℕ, Real.log q ≤ ((scale τ X : ℕ) : ℝ) ^ τ →
      q * (3 * scale τ X) ^ (high τ (scale τ X)) ≤ X := by
  have hsc : Tendsto (scale τ) atTop atTop := Omega22.scale_atTop hτ
  have hY : Tendsto (fun X : ℕ => ((scale τ X : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hsc
  have hA : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hL : Tendsto (fun X : ℕ => Real.log (Real.log X)) atTop atTop :=
    Real.tendsto_log_atTop.comp hA
  have hLL : Tendsto (fun X : ℕ => Real.log (Real.log (Real.log X))) atTop atTop :=
    Real.tendsto_log_atTop.comp hL
  filter_upwards [hA.eventually_gt_atTop 0, hL.eventually_ge_atTop 1, hLL.eventually_ge_atTop 7,
    hY.eventually_ge_atTop (Real.exp 1), hY.eventually (log_add_due_le hτ), eventually_ge_atTop 2]
    with X hA0 hL1 hLL7 hYe hYl hX2
  intro q hq
  rcases Nat.eq_zero_or_pos q with rfl | hq0
  · simp
  have hX0 : (0 : ℝ) < X := by
    have : (2 : ℝ) ≤ X := by exact_mod_cast hX2
    linarith
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq0
  -- le grandezze in gioco
  have he1 : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hy1 : (1 : ℝ) ≤ ((scale τ X : ℕ) : ℝ) := he1.trans hYe
  have hy0 : (0 : ℝ) < ((scale τ X : ℕ) : ℝ) := by linarith
  have hl1 : 1 ≤ Real.log ((scale τ X : ℕ) : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos 1) hYe
    rwa [Real.log_exp] at h
  have hu : 0 < Omega22.uu τ X := by
    rw [Omega22.uu]
    exact div_pos (mul_pos hτ hA0) (by linarith)
  have hyY0 : ((scale τ X : ℕ) : ℝ) ≤ Omega22.Y0 τ X := by
    show ((⌊Omega22.Y0 τ X⌋₊ : ℕ) : ℝ) ≤ Omega22.Y0 τ X
    exact Nat.floor_le (Real.rpow_nonneg hu.le _)
  have hs : ((scale τ X : ℕ) : ℝ) ^ τ ≤ Omega22.uu τ X := by
    calc ((scale τ X : ℕ) : ℝ) ^ τ ≤ Omega22.Y0 τ X ^ τ := Real.rpow_le_rpow hy0.le hyY0 hτ.le
      _ = Omega22.uu τ X := by rw [Omega22.Y0, one_div, Real.rpow_inv_rpow hu.le hτ.ne']
  have hlogy : Real.log ((scale τ X : ℕ) : ℝ) ≤ (1 / τ) * Real.log (Omega22.uu τ X) := by
    calc Real.log ((scale τ X : ℕ) : ℝ) ≤ Real.log (Omega22.Y0 τ X) := Real.log_le_log hy0 hyY0
      _ = (1 / τ) * Real.log (Omega22.uu τ X) := by rw [Omega22.Y0, Real.log_rpow hu]
  have hL0 : Real.log (Real.log X) ≠ 0 := by linarith
  have hAL : 0 ≤ Real.log X / Real.log (Real.log X) := div_nonneg hA0.le (by linarith)
  have huA : Omega22.uu τ X ≤ Real.log X / Real.log (Real.log X) := by
    rw [Omega22.uu]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_left hA0.le hτ1) (by linarith)
  have hlogu : Real.log (Omega22.uu τ X) ≤ Real.log (Real.log X) - Real.log (Real.log (Real.log X)) := by
    calc Real.log (Omega22.uu τ X) ≤ Real.log (Real.log X / Real.log (Real.log X)) :=
          Real.log_le_log hu huA
      _ = Real.log (Real.log X) - Real.log (Real.log (Real.log X)) := Real.log_div hA0.ne' hL0
  have huτ : Omega22.uu τ X * (1 / τ) = Real.log X / Real.log (Real.log X) := by
    rw [Omega22.uu]
    field_simp
  -- il termine principale
  have hmain : ((scale τ X : ℕ) : ℝ) ^ τ * Real.log ((scale τ X : ℕ) : ℝ) ≤
      Real.log X / Real.log (Real.log X) *
        (Real.log (Real.log X) - Real.log (Real.log (Real.log X))) := by
    calc ((scale τ X : ℕ) : ℝ) ^ τ * Real.log ((scale τ X : ℕ) : ℝ)
        ≤ Omega22.uu τ X * ((1 / τ) * Real.log (Omega22.uu τ X)) :=
          mul_le_mul hs hlogy (by linarith) hu.le
      _ = (Omega22.uu τ X * (1 / τ)) * Real.log (Omega22.uu τ X) := by ring
      _ = Real.log X / Real.log (Real.log X) * Real.log (Omega22.uu τ X) := by rw [huτ]
      _ ≤ Real.log X / Real.log (Real.log X) *
            (Real.log (Real.log X) - Real.log (Real.log (Real.log X))) :=
          mul_le_mul_of_nonneg_left hlogu hAL
  have hAL7 : Real.log X / Real.log (Real.log X) *
        (Real.log (Real.log X) - Real.log (Real.log (Real.log X))) +
      7 * (Real.log X / Real.log (Real.log X)) ≤ Real.log X := by
    have e : Real.log X / Real.log (Real.log X) * Real.log (Real.log X) = Real.log X :=
      div_mul_cancel₀ _ hL0
    have h7 : 0 ≤ Real.log X / Real.log (Real.log X) * (Real.log (Real.log (Real.log X)) - 7) :=
      mul_nonneg hAL (by linarith)
    nlinarith [e, h7]
  have hsAL : ((scale τ X : ℕ) : ℝ) ^ τ ≤ Real.log X / Real.log (Real.log X) := hs.trans huA
  -- l'esponente `high`
  set y : ℝ := ((scale τ X : ℕ) : ℝ) with hydef
  set s : ℝ := y ^ τ with hsdef
  set l : ℝ := Real.log y with hldef
  have hs0 : 0 ≤ s := Real.rpow_nonneg hy0.le _
  have hw0 : 0 ≤ 1 / l := div_nonneg (by norm_num) (by linarith)
  have hw1 : 1 / l ≤ 1 := by
    rw [div_le_one (by linarith)]
    exact hl1
  have hwl : 1 / l * l = 1 := by
    field_simp
  have hhigh : (high τ (scale τ X) : ℝ) ≤ (1 + 1 / l) * s + 1 := by
    show ((⌈(1 + 1 / l) * s⌉₊ : ℕ) : ℝ) ≤ (1 + 1 / l) * s + 1
    exact (Nat.ceil_lt_add_one (mul_nonneg (by linarith) hs0)).le
  have hc : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
    linarith
  have hc0 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hlog3y : Real.log (3 * y) = Real.log 3 + l := Real.log_mul (by norm_num) hy0.ne'
  have hl3y : 0 ≤ Real.log (3 * y) := by
    rw [hlog3y]
    linarith
  have hprod : (high τ (scale τ X) : ℝ) * Real.log (3 * y) ≤
      ((1 + 1 / l) * s + 1) * (Real.log 3 + l) := by
    rw [← hlog3y]
    exact mul_le_mul_of_nonneg_right hhigh hl3y
  have hexp : ((1 + 1 / l) * s + 1) * (Real.log 3 + l) =
      s * l + s + s * Real.log 3 + 1 / l * (s * Real.log 3) + Real.log 3 + l := by
    linear_combination s * hwl
  have hwsc : 1 / l * (s * Real.log 3) ≤ s * Real.log 3 :=
    mul_le_of_le_one_left (mul_nonneg hs0 hc0) hw1
  have h2s : s * Real.log 3 ≤ s * 2 := mul_le_mul_of_nonneg_left hc hs0
  have htot : Real.log q + (high τ (scale τ X) : ℝ) * Real.log (3 * y) ≤ Real.log X := by
    linarith [hprod, hexp, hwsc, h2s, hc, hYl, hmain, hsAL, hAL7, hq]
  -- dai logaritmi ai numeri
  have hpow : (0 : ℝ) < (3 * y) ^ (high τ (scale τ X)) := pow_pos (by linarith) _
  have hpos : (0 : ℝ) < q * (3 * y) ^ (high τ (scale τ X)) := mul_pos hqpos hpow
  have key : Real.log (q * (3 * y) ^ (high τ (scale τ X))) ≤ Real.log X := by
    rw [Real.log_mul hqpos.ne' hpow.ne', Real.log_pow]
    exact htot
  have hreal := (Real.log_le_log_iff hpos hX0).mp key
  rw [hydef] at hreal
  exact_mod_cast hreal

/-- **Il vincolo di altezza chiesto.** Per `0 < τ ≤ 1` e `θ ≤ τ` (in particolare `0 < θ < τ < 1`),
definitivamente in `X`, per ogni `q` con `log q ≤ Y^θ`: `q·(3Y)^(high τ Y) ≤ X`. -/
theorem altezza {θ τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hθτ : θ ≤ τ) :
    ∀ᶠ X : ℕ in atTop, ∀ q : ℕ, Real.log q ≤ ((scale τ X : ℕ) : ℝ) ^ θ →
      q * (3 * scale τ X) ^ (high τ (scale τ X)) ≤ X := by
  filter_upwards [altezza_base hτ hτ1, (Omega22.scale_atTop hτ).eventually_ge_atTop 1]
    with X h h1 q hq
  exact h q (hq.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast h1) hθτ))

/-- **Il vincolo di altezza con la stima della nota.** Per `0 < τ ≤ 1`, `θ < τ` e ogni costante `C`,
definitivamente in `X`, per ogni `q` con `log q ≤ C·Y^θ·log Y`: `q·(3Y)^(high τ Y) ≤ X`. -/
theorem altezza_crt {θ τ C : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hθτ : θ < τ) :
    ∀ᶠ X : ℕ in atTop, ∀ q : ℕ,
      Real.log q ≤ C * ((scale τ X : ℕ) : ℝ) ^ θ * Real.log ((scale τ X : ℕ) : ℝ) →
      q * (3 * scale τ X) ^ (high τ (scale τ X)) ≤ X := by
  have hY : Tendsto (fun X : ℕ => ((scale τ X : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (Omega22.scale_atTop hτ)
  filter_upwards [altezza_base hτ hτ1, hY.eventually (crt_le (C := C) hθτ)] with X h h2 q hq
  exact h q (hq.trans h2)

end Korselt.Almost.Altezza

#print axioms Korselt.Almost.Altezza.altezza_crt
