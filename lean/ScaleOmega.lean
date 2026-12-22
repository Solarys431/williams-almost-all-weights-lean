module

public import EsponenteOmega

@[expose] public section

set_option autoImplicit false

/-!
# Raccordo di soglia per il §6 (QUASI_TUTTI_22)

Con `Y = scale τ X = ⌊(τ·log X / log log X)^(1/τ)⌋` e `low τ Y = ⌊(1 − 1/log Y)·Y^τ⌋`:

1. `scale_atTop`: `scale τ X → ∞`;
2. `low_eventually`: per `0 < t < τ`, definitivamente `t·log X / log log X ≤ low τ (scale τ X)`.

Idea di 2: `(1 − 1/log Y)·Y^τ = P(X)·u(X)` con `u = τ·log X / log log X` e
`P = (1 − 1/log Y)·(Y/Y₀)^τ → 1`, dove `Y₀ = u^(1/τ)`. Con `t' = (t + τ)/2`: definitivamente `P ≥ t'/τ` e
`((t' − t)/τ)·u ≥ 1`, e la parte intera perde meno di 1.

Opus 5.5, 22 dicembre 2026.
-/

namespace Omega22

open Filter Topology

/-- La scala dei pesi: `Y = ⌊(τ·log X / log log X)^(1/τ)⌋`. -/
noncomputable def scale (τ : ℝ) (X : ℕ) : ℕ :=
  ⌊(τ * Real.log X / Real.log (Real.log X)) ^ (1 / τ)⌋₊

/-- La soglia sul numero dei fattori: `⌊(1 − 1/log Y)·Y^τ⌋`. -/
noncomputable def low (τ : ℝ) (Y : ℕ) : ℕ :=
  ⌊(1 - 1 / Real.log Y) * (Y : ℝ) ^ τ⌋₊

/-- `u(X) = τ·log X / log log X`. -/
noncomputable def uu (τ : ℝ) (X : ℕ) : ℝ := τ * Real.log X / Real.log (Real.log X)

/-- `Y₀(X) = u(X)^(1/τ)`, così `scale τ X = ⌊Y₀(X)⌋`. -/
noncomputable def Y0 (τ : ℝ) (X : ℕ) : ℝ := uu τ X ^ (1 / τ)

theorem scale_eq (τ : ℝ) (X : ℕ) : scale τ X = ⌊Y0 τ X⌋₊ := rfl

/-- `τ·y / log y → ∞` per `y → ∞`. -/
theorem tendsto_mul_div_log {τ : ℝ} (hτ : 0 < τ) :
    Tendsto (fun y : ℝ => τ * y / Real.log y) atTop atTop := by
  rw [tendsto_atTop]
  intro b
  have hc : 0 < τ / (|b| + 1) := by positivity
  filter_upwards [Real.isLittleO_log_id_atTop.bound hc, eventually_gt_atTop (1 : ℝ)] with y hy hy1
  have hlog : 0 < Real.log y := Real.log_pos hy1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hlog, id_eq,
    abs_of_pos (show (0 : ℝ) < y by linarith)] at hy
  rw [le_div_iff₀ hlog]
  have hb : b ≤ |b| + 1 := by have := le_abs_self b; linarith
  have h2 : (|b| + 1) * Real.log y ≤ τ * y := by
    calc (|b| + 1) * Real.log y ≤ (|b| + 1) * (τ / (|b| + 1) * y) :=
          mul_le_mul_of_nonneg_left hy (by positivity)
      _ = τ * y := by field_simp
  calc b * Real.log y ≤ (|b| + 1) * Real.log y := mul_le_mul_of_nonneg_right hb hlog.le
    _ ≤ τ * y := h2

theorem tendsto_uu {τ : ℝ} (hτ : 0 < τ) : Tendsto (uu τ) atTop atTop :=
  (tendsto_mul_div_log hτ).comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

theorem tendsto_Y0 {τ : ℝ} (hτ : 0 < τ) : Tendsto (Y0 τ) atTop atTop :=
  (tendsto_rpow_atTop (by positivity : (0 : ℝ) < 1 / τ)).comp (tendsto_uu hτ)

/-- **1.** La scala tende all'infinito. -/
theorem scale_atTop {τ : ℝ} (hτ : 0 < τ) : Tendsto (scale τ) atTop atTop :=
  tendsto_nat_floor_atTop.comp (tendsto_Y0 hτ)

/-- **2.** Per `0 < t < τ`, definitivamente `t·log X / log log X ≤ low τ (scale τ X)`. -/
theorem low_eventually {τ : ℝ} (hτ : 0 < τ) (t : ℝ) (ht : 0 < t) (hlt : t < τ) :
    ∀ᶠ X : ℕ in atTop, t * Real.log X / Real.log (Real.log X) ≤ low τ (scale τ X) := by
  have hτ0 : τ ≠ 0 := hτ.ne'
  -- t' tra t e τ
  have htt' : t < (t + τ) / 2 := by linarith
  have ht'τ : (t + τ) / 2 < τ := by linarith
  -- (scale/Y₀)^τ → 1
  have hratio : Tendsto (fun X : ℕ => ((scale τ X : ℕ) : ℝ) / Y0 τ X) atTop (𝓝 1) :=
    tendsto_nat_floor_div_atTop.comp (tendsto_Y0 hτ)
  have hpow : Tendsto (fun X : ℕ => (((scale τ X : ℕ) : ℝ) / Y0 τ X) ^ τ) atTop (𝓝 1) := by
    have h := hratio.rpow_const (p := τ) (Or.inl one_ne_zero)
    rwa [Real.one_rpow] at h
  -- 1 − 1/log Y → 1
  have h1 : Tendsto (fun X : ℕ => Real.log ((scale τ X : ℕ) : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (scale_atTop hτ))
  have h2 : Tendsto (fun X : ℕ => 1 / Real.log ((scale τ X : ℕ) : ℝ)) atTop (𝓝 0) := by
    simp only [one_div]
    exact tendsto_inv_atTop_zero.comp h1
  have hlogY : Tendsto (fun X : ℕ => 1 - 1 / Real.log ((scale τ X : ℕ) : ℝ)) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub h2
    rwa [sub_zero] at h
  -- P → 1
  have hP := hlogY.mul hpow
  rw [mul_one] at hP
  have hevP := hP.eventually_const_lt (show (t + τ) / 2 / τ < 1 by rw [div_lt_one hτ]; exact ht'τ)
  have hevu := (tendsto_uu hτ).eventually_ge_atTop (τ / ((t + τ) / 2 - t))
  have hevpos := (tendsto_uu hτ).eventually_gt_atTop 0
  filter_upwards [hevP, hevu, hevpos] with X hPX hu hpos
  have hY0pos : 0 < Y0 τ X := Real.rpow_pos_of_pos hpos _
  have hY0τ : Y0 τ X ^ τ = uu τ X := by
    rw [Y0, one_div, Real.rpow_inv_rpow hpos.le hτ0]
  have hYnn : (0 : ℝ) ≤ ((scale τ X : ℕ) : ℝ) := Nat.cast_nonneg _
  have hYτ : ((scale τ X : ℕ) : ℝ) ^ τ = (((scale τ X : ℕ) : ℝ) / Y0 τ X) ^ τ * uu τ X := by
    rw [Real.div_rpow hYnn hY0pos.le, hY0τ]
    field_simp [hpos.ne']
  have hzge : (t + τ) / 2 / τ * uu τ X ≤
      (1 - 1 / Real.log ((scale τ X : ℕ) : ℝ)) * ((scale τ X : ℕ) : ℝ) ^ τ := by
    rw [hYτ, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hPX.le hpos.le
  have hfl : (1 - 1 / Real.log ((scale τ X : ℕ) : ℝ)) * ((scale τ X : ℕ) : ℝ) ^ τ <
      (low τ (scale τ X) : ℝ) + 1 := Nat.lt_floor_add_one _
  have hgap : 1 ≤ ((t + τ) / 2 - t) / τ * uu τ X := by
    have hd : 0 < (t + τ) / 2 - t := by linarith
    have hone : ((t + τ) / 2 - t) / τ * (τ / ((t + τ) / 2 - t)) = 1 := by
      rw [div_mul_div_comm, mul_comm ((t + τ) / 2 - t) τ]
      exact div_self (mul_ne_zero hτ0 hd.ne')
    calc (1 : ℝ) = ((t + τ) / 2 - t) / τ * (τ / ((t + τ) / 2 - t)) := hone.symm
      _ ≤ ((t + τ) / 2 - t) / τ * uu τ X := mul_le_mul_of_nonneg_left hu (by positivity)
  have heq : t * Real.log X / Real.log (Real.log X) = t / τ * uu τ X := by
    rw [uu]
    field_simp
  rw [heq]
  have hsplit : (t + τ) / 2 / τ * uu τ X = t / τ * uu τ X + ((t + τ) / 2 - t) / τ * uu τ X := by
    ring
  linarith

end Omega22
