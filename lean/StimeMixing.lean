module

public import DensitaWilliams

@[expose] public section

set_option autoImplicit false

/-!
# Le stime reali dei parametri di `Mixing`

Con `Y = scale τ X`, per `θ < τ`, `0 < τ < 1`, `η > 0`, `τ + η < 1` e `1 − β < η/8`, definitivamente in `X`,
per ogni `N H q D : ℕ` con `Y^β ≤ N`, `N/2 ≤ H`, `log q ≤ C·Y^θ·log Y`, `1 ≤ D ≤ 2q²`, posto `p = Y^τ/H`:

* `0 < p ≤ 1/2`;
* `log p ≤ −(1 − τ − η/4)·log(2Y)`              (campo `decay`);
* `log(4D) ≤ (η/4)·log X`                       (campo `groupSize`);
* `log(4D) < Y^τ·(1/log Y)²/8`                  (campo `tails`).

Non servono `0 < θ`, `C > 0`, `H ≤ N ≤ Y` né la condizione su `(τ − θ)/10`: l'enunciato è più forte di quello
chiesto. Si usa `β > τ`, che segue da `1 − β < η/8` e `τ + η < 1`.

Strumento unico: `potenza_log`, cioè `A·(log y)^k ≤ y^s` definitivamente, per `s > 0`
(da `isLittleO_log_rpow_rpow_atTop`). Più `Densita.scale_pow_le_log`: `Y^τ ≤ log X`.

Opus 5.5, 22 dicembre 2026.
-/

noncomputable section
namespace Korselt.Almost.Stime

open Filter Real Korselt.Almost

/-- `A·(log y)^k ≤ y^s` definitivamente, per ogni costante `A`, ogni `k` e ogni `s > 0`. -/
theorem potenza_log {s : ℝ} (hs : 0 < s) (k : ℕ) (A : ℝ) :
    ∀ᶠ y : ℝ in atTop, A * Real.log y ^ k ≤ y ^ s := by
  have hA1 : 0 < |A| + 1 := by positivity
  have hb := (isLittleO_log_rpow_rpow_atTop (k : ℝ) hs).bound (one_div_pos.mpr hA1)
  filter_upwards [hb, eventually_ge_atTop 1] with y h1 hy
  have hl : 0 ≤ Real.log y := Real.log_nonneg hy
  have hk : 0 ≤ Real.log y ^ k := pow_nonneg hl k
  have hp : 0 ≤ y ^ s := Real.rpow_nonneg (by linarith) _
  rw [Real.rpow_natCast, Real.norm_of_nonneg hk, Real.norm_of_nonneg hp] at h1
  have h2 : (|A| + 1) * Real.log y ^ k ≤ y ^ s := by
    have h := mul_le_mul_of_nonneg_left h1 hA1.le
    have he : (|A| + 1) * (1 / (|A| + 1) * y ^ s) = y ^ s := by field_simp
    linarith
  have h3 : A * Real.log y ^ k ≤ |A| * Real.log y ^ k :=
    mul_le_mul_of_nonneg_right (le_abs_self A) hk
  nlinarith

/-- **Le stime dei parametri di `Mixing`.** -/
theorem stime_mixing {θ τ η β C : ℝ} (hθτ : θ < τ) (hτ : 0 < τ) (hτ1 : τ < 1) (hη : 0 < η)
    (hτη : τ + η < 1) (hβ : 1 - β < η / 8) :
    ∀ᶠ X : ℕ in atTop, ∀ N H q D : ℕ,
      ((scale τ X : ℕ) : ℝ) ^ β ≤ N → (N : ℝ) / 2 ≤ H →
      Real.log q ≤ C * ((scale τ X : ℕ) : ℝ) ^ θ * Real.log ((scale τ X : ℕ) : ℝ) →
      1 ≤ D → D ≤ 2 * q ^ 2 →
      0 < ((scale τ X : ℕ) : ℝ) ^ τ / H ∧
      ((scale τ X : ℕ) : ℝ) ^ τ / H ≤ 1 / 2 ∧
      Real.log (((scale τ X : ℕ) : ℝ) ^ τ / H) ≤
        -(1 - τ - η / 4) * Real.log (2 * ((scale τ X : ℕ) : ℝ)) ∧
      Real.log (4 * (D : ℝ)) ≤ (η / 4) * Real.log X ∧
      Real.log (4 * (D : ℝ)) <
        ((scale τ X : ℕ) : ℝ) ^ τ * (1 / Real.log ((scale τ X : ℕ) : ℝ)) ^ 2 / 8 := by
  have hβτ : 0 < β - τ := by linarith
  have hsθ : 0 < τ - θ := by linarith
  have hc : 0 < η / 4 - (1 - β) := by linarith
  have hY : Tendsto (fun X : ℕ => ((scale τ X : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (Omega22.scale_atTop hτ)
  filter_upwards [Densita.scale_pow_le_log hτ hτ1.le, hY.eventually_ge_atTop 1,
    hY.eventually (potenza_log hβτ 0 4),
    hY.eventually (Real.tendsto_log_atTop.eventually_ge_atTop (2 * Real.log 2 / (η / 4 - (1 - β)))),
    hY.eventually (Real.tendsto_log_atTop.eventually_gt_atTop 0),
    hY.eventually (potenza_log hsθ 1 (16 * C / η)),
    hY.eventually (potenza_log hτ 0 (8 * Real.log 8 / η)),
    hY.eventually (potenza_log hsθ 3 (32 * C)),
    hY.eventually (potenza_log hτ 2 (32 * Real.log 8))]
    with X hlogX hy1 h4 hbig hlpos hc1 hc0 hd3 hd2
  intro N H q D hN hH hq hD1 hD2
  set y : ℝ := ((scale τ X : ℕ) : ℝ) with hydef
  set l : ℝ := Real.log y with hldef
  simp only [pow_zero, mul_one, pow_one] at h4 hc1 hc0
  have hy0 : 0 < y := by linarith
  have hyτ : 0 < y ^ τ := Real.rpow_pos_of_pos hy0 _
  have hyθ : 0 ≤ y ^ θ := Real.rpow_nonneg hy0.le _
  have hyβ : 0 < y ^ β := Real.rpow_pos_of_pos hy0 _
  have hHlow : y ^ β / 2 ≤ H := by linarith
  have hH0 : (0 : ℝ) < H := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- y^β ≥ 4·y^τ
  have hsplit : y ^ β = y ^ τ * y ^ (β - τ) := by
    rw [← Real.rpow_add hy0]
    congr 1
    ring
  have hβ4 : 4 * y ^ τ ≤ y ^ β := by
    rw [hsplit]
    nlinarith
  -- log(4D) ≤ log 8 + 2·C·y^θ·log y
  have hq1 : 1 ≤ q := by
    rcases Nat.eq_zero_or_pos q with h | h
    · subst h
      simp at hD2
      omega
    · exact h
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hDR : (D : ℝ) ≤ 2 * (q : ℝ) ^ 2 := by exact_mod_cast hD2
  have hD1R : (1 : ℝ) ≤ D := by exact_mod_cast hD1
  have hlogD : Real.log (4 * (D : ℝ)) ≤ Real.log 8 + 2 * (C * y ^ θ * l) := by
    have h := Real.log_le_log (by positivity) (show 4 * (D : ℝ) ≤ 8 * (q : ℝ) ^ 2 by linarith)
    have e : Real.log (8 * (q : ℝ) ^ 2) = Real.log 8 + 2 * Real.log q := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      push_cast
      ring
    linarith
  -- 2·C·y^θ·log y ≤ (η/8)·y^τ
  have hθsplit : y ^ θ * y ^ (τ - θ) = y ^ τ := by
    rw [← Real.rpow_add hy0]
    congr 1
    ring
  have hCl : C * l ≤ η / 16 * y ^ (τ - θ) := by
    have h := mul_le_mul_of_nonneg_left hc1 (by positivity : (0 : ℝ) ≤ η / 16)
    have e : η / 16 * (16 * C / η * l) = C * l := by field_simp
    linarith
  have hC2 : 2 * (C * y ^ θ * l) ≤ η / 8 * y ^ τ := by
    have h := mul_le_mul_of_nonneg_left hCl hyθ
    have e1 : y ^ θ * (C * l) = C * y ^ θ * l := by ring
    have e2 : y ^ θ * (η / 16 * y ^ (τ - θ)) = η / 16 * y ^ τ := by rw [← hθsplit]; ring
    linarith
  have hl8 : Real.log 8 ≤ η / 8 * y ^ τ := by
    have h := mul_le_mul_of_nonneg_left hc0 (by positivity : (0 : ℝ) ≤ η / 8)
    have e : η / 8 * (8 * Real.log 8 / η) = Real.log 8 := by field_simp
    linarith
  refine ⟨div_pos hyτ hH0, ?_, ?_, ?_, ?_⟩
  · -- p ≤ 1/2
    rw [div_le_iff₀ hH0]
    linarith
  · -- decay
    have hlogH : β * l - Real.log 2 ≤ Real.log H := by
      have h := Real.log_le_log (by positivity) hHlow
      rw [Real.log_div hyβ.ne' (by norm_num), Real.log_rpow hy0] at h
      exact h
    rw [Real.log_div hyτ.ne' hH0.ne', Real.log_rpow hy0, Real.log_mul (by norm_num) hy0.ne']
    have hcl : 2 * Real.log 2 ≤ (η / 4 - (1 - β)) * l := by
      have := (div_le_iff₀ hc).mp hbig
      linarith
    have h5 : 0 ≤ (τ + η / 4) * Real.log 2 := by positivity
    nlinarith
  · -- groupSize
    have h := mul_le_mul_of_nonneg_left hlogX (by positivity : (0 : ℝ) ≤ η / 4)
    linarith
  · -- tails
    have hl0 : 0 < l := hlpos
    have hl2 : 0 < 8 * l ^ 2 := by positivity
    have hlog8 : 0 ≤ Real.log 8 := Real.log_nonneg (by norm_num)
    -- 16·C·y^θ·l³ ≤ y^τ/2
    have hA : 16 * (C * y ^ θ * l) * l ^ 2 ≤ y ^ τ / 2 := by
      have h := mul_le_mul_of_nonneg_left hd3 hyθ
      have e1 : y ^ θ * (32 * C * l ^ 3) = 2 * (16 * (C * y ^ θ * l) * l ^ 2) := by ring
      have e2 : y ^ θ * y ^ (τ - θ) = y ^ τ := hθsplit
      linarith
    -- 8·log 8·l² ≤ y^τ/4
    have hB : 8 * Real.log 8 * l ^ 2 ≤ y ^ τ / 4 := by linarith
    have hmain : Real.log (4 * (D : ℝ)) * (8 * l ^ 2) < y ^ τ := by
      calc Real.log (4 * (D : ℝ)) * (8 * l ^ 2)
          ≤ (Real.log 8 + 2 * (C * y ^ θ * l)) * (8 * l ^ 2) :=
            mul_le_mul_of_nonneg_right hlogD hl2.le
        _ = 8 * Real.log 8 * l ^ 2 + 8 * (2 * (C * y ^ θ * l)) * l ^ 2 := by ring
        _ ≤ y ^ τ / 4 + y ^ τ / 2 := by linarith
        _ < y ^ τ := by linarith
    have e : y ^ τ * (1 / l) ^ 2 / 8 = y ^ τ / (8 * l ^ 2) := by
      field_simp
    rw [e, lt_div_iff₀ hl2]
    exact hmain

/-- **La forma chiesta**, con le ipotesi esatte del messaggio (alcune non servono). -/
theorem stime_mixing_richiesta {θ τ η β C : ℝ} (hθ : 0 < θ) (hθτ : θ < τ) (hτ1 : τ < 1)
    (hη : 0 < η) (hτη : τ + η < 1) (hβ : 1 - β < min (η / 8) ((τ - θ) / 10)) :
    ∀ᶠ X : ℕ in atTop, ∀ N H q D : ℕ,
      ((scale τ X : ℕ) : ℝ) ^ β ≤ N → (N : ℝ) / 2 ≤ H →
      Real.log q ≤ C * ((scale τ X : ℕ) : ℝ) ^ θ * Real.log ((scale τ X : ℕ) : ℝ) →
      1 ≤ D → D ≤ 2 * q ^ 2 →
      0 < ((scale τ X : ℕ) : ℝ) ^ τ / H ∧
      ((scale τ X : ℕ) : ℝ) ^ τ / H ≤ 1 / 2 ∧
      Real.log (((scale τ X : ℕ) : ℝ) ^ τ / H) ≤
        -(1 - τ - η / 4) * Real.log (2 * ((scale τ X : ℕ) : ℝ)) ∧
      Real.log (4 * (D : ℝ)) ≤ (η / 4) * Real.log X ∧
      Real.log (4 * (D : ℝ)) <
        ((scale τ X : ℕ) : ℝ) ^ τ * (1 / Real.log ((scale τ X : ℕ) : ℝ)) ^ 2 / 8 :=
  stime_mixing hθτ (hθ.trans hθτ) hτ1 hη hτη (lt_of_lt_of_le hβ (min_le_left _ _))

end Korselt.Almost.Stime

#print axioms Korselt.Almost.Stime.stime_mixing
