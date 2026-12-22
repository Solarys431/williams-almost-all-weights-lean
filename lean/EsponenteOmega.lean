module

public import SommaInversiPrimi
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

set_option autoImplicit false

/-!
# L'esponente del §6: X^(1−τ+ε)

Per ogni τ > 0 ed ε > 0, definitivamente in X, ogni k ≥ τ·log X / log log X dà

    #{1 ≤ n ≤ X : ω(n) ≥ k} ≤ X^(1 − τ + ε).

Dal maggiorante esplicito `conteggio_omega_finale`, con k₀ = ⌈τL/L₂⌉ (L = log X, L₂ = log L), la monotonia in k,
la stima C ≤ 14·L₂ della costante e la disuguaglianza reale `nucleo`.

Opus 5.5, 22 dicembre 2026.
-/

namespace Omega22

open Finset Filter

/-- `molti X k` decresce in `k`. -/
theorem molti_anti {X k k' : ℕ} (h : k ≤ k') : molti X k' ⊆ molti X k := by
  intro n hn
  rw [molti, mem_filter] at hn ⊢
  exact ⟨hn.1, le_trans h hn.2⟩

/-- `#molti X k ≤ X`. -/
theorem molti_card_le (X k : ℕ) : (molti X k).card ≤ X := by
  calc (molti X k).card ≤ (Ioc 0 X).card := card_le_card (filter_subset _ _)
    _ = X := by simp

/-- `log ⌊log₂ X⌋ ≤ log log X + 1` per `X ≥ 2`. -/
theorem log_natLog_le (X : ℕ) (hX : 2 ≤ X) :
    Real.log (Nat.log 2 X) ≤ Real.log (Real.log X) + 1 := by
  have hJ1 : 0 < Nat.log 2 X := Nat.log_pos (by norm_num) hX
  have hpow : 2 ^ Nat.log 2 X ≤ X := Nat.pow_log_le_self 2 (by omega)
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hJpos : (0 : ℝ) < Nat.log 2 X := by exact_mod_cast hJ1
  have hJlog : (Nat.log 2 X : ℝ) * Real.log 2 ≤ Real.log X := by
    rw [← Real.log_pow]
    apply Real.log_le_log (by positivity)
    exact_mod_cast hpow
  have hlogX : 0 < Real.log X := lt_of_lt_of_le (by positivity) hJlog
  have h1 : Real.log (Nat.log 2 X) ≤ Real.log (Real.log X) - Real.log (Real.log 2) := by
    rw [← Real.log_div hlogX.ne' hlog2.ne']
    apply Real.log_le_log hJpos
    rw [le_div_iff₀ hlog2]
    exact hJlog
  have h2 : -1 ≤ Real.log (Real.log 2) := by
    rw [Real.le_log_iff_exp_le hlog2]
    have he1 : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.exp_one_gt_d9
      norm_num at this
      linarith
    have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 2) he1
    have hl2 := Real.log_two_gt_d9
    norm_num at hl2
    rw [Real.exp_neg]
    have h12 : (2 : ℝ)⁻¹ = 1 / 2 := by norm_num
    linarith
  linarith

/-- La costante del maggiorante finale è al più `14·log log X` quando `log log X ≥ 9`. -/
theorem costante_le (X : ℕ) (hX : 2 ≤ X) (hL2 : 9 ≤ Real.log (Real.log X)) :
    Real.exp 1 * (1 / 2 + 4 * (1 + Real.log (Nat.log 2 X))) ≤ 14 * Real.log (Real.log X) := by
  have h := log_natLog_le X hX
  have hJ0 : 0 ≤ Real.log (Nat.log 2 X) :=
    Real.log_nonneg (by exact_mod_cast Nat.log_pos (by norm_num) hX)
  have hA0 : 0 ≤ 1 / 2 + 4 * (1 + Real.log (Nat.log 2 X)) := by linarith
  have he : Real.exp 1 ≤ 2.72 := by
    have := Real.exp_one_lt_d9
    norm_num at this
    linarith
  calc Real.exp 1 * (1 / 2 + 4 * (1 + Real.log (Nat.log 2 X)))
      ≤ 2.72 * (1 / 2 + 4 * (1 + Real.log (Nat.log 2 X))) := mul_le_mul_of_nonneg_right he hA0
    _ ≤ 2.72 * (1 / 2 + 4 * (1 + (Real.log (Real.log X) + 1))) := by gcongr
    _ ≤ 14 * Real.log (Real.log X) := by linarith

/-- **Il nucleo reale.** Con `L₂ = log L`, `log L₂ ≤ ε/(4τ)·L₂`, `log 14 − log τ ≤ ε/(2τ)·L₂`, `0 < C ≤ 14·L₂`,
`ε < τ` e `k₀ ≥ τL/L₂`, vale `(C/k₀)^k₀ ≤ exp((ε − τ)·L)`. -/
theorem nucleo {τ ε L L2 C : ℝ} {k0 : ℕ} (hτ : 0 < τ) (hετ : ε < τ) (hLpos : 0 < L)
    (hL2pos : 0 < L2) (hL2def : L2 = Real.log L) (h1 : Real.log L2 ≤ ε / (4 * τ) * L2)
    (h2 : Real.log 14 - Real.log τ ≤ ε / (2 * τ) * L2) (hC : 0 < C) (hC14 : C ≤ 14 * L2)
    (hk0 : τ * L / L2 ≤ k0) (hk0pos : 0 < k0) :
    (C / k0) ^ k0 ≤ Real.exp ((ε - τ) * L) := by
  have hτ0 : τ ≠ 0 := hτ.ne'
  have hL0 : L ≠ 0 := hLpos.ne'
  have hL20 : L2 ≠ 0 := hL2pos.ne'
  have hk0r : (0 : ℝ) < k0 := by exact_mod_cast hk0pos
  have ha : 0 < τ * L / L2 := by positivity
  have hqpos : 0 < 14 * L2 ^ 2 / (τ * L) := by positivity
  -- C/k₀ ≤ q
  have hCq : C / k0 ≤ 14 * L2 ^ 2 / (τ * L) := by
    rw [div_le_iff₀ hk0r]
    calc C ≤ 14 * L2 := hC14
      _ = 14 * L2 ^ 2 / (τ * L) * (τ * L / L2) := by field_simp
      _ ≤ 14 * L2 ^ 2 / (τ * L) * k0 := mul_le_mul_of_nonneg_left hk0 hqpos.le
  -- log q
  have hlogq : Real.log (14 * L2 ^ 2 / (τ * L)) =
      Real.log 14 + 2 * Real.log L2 - Real.log τ - L2 := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_pow, Real.log_mul hτ0 hL0, ← hL2def]
    push_cast
    ring
  have hsum : Real.log 14 + 2 * Real.log L2 - Real.log τ ≤ ε / τ * L2 := by
    have e1 : 2 * Real.log L2 ≤ ε / (2 * τ) * L2 := by
      calc 2 * Real.log L2 ≤ 2 * (ε / (4 * τ) * L2) := by linarith
        _ = ε / (2 * τ) * L2 := by field_simp; ring
    calc Real.log 14 + 2 * Real.log L2 - Real.log τ
        = (Real.log 14 - Real.log τ) + 2 * Real.log L2 := by ring
      _ ≤ ε / (2 * τ) * L2 + ε / (2 * τ) * L2 := add_le_add h2 e1
      _ = ε / τ * L2 := by field_simp; ring
  have hlogq_neg : Real.log (14 * L2 ^ 2 / (τ * L)) ≤ 0 := by
    rw [hlogq]
    have hle1 : ε / τ * L2 ≤ L2 := by
      have : ε / τ ≤ 1 := by rw [div_le_one hτ]; exact hετ.le
      nlinarith
    linarith
  have hlogq_le : (τ * L / L2) * Real.log (14 * L2 ^ 2 / (τ * L)) ≤ (ε - τ) * L := by
    rw [hlogq]
    calc (τ * L / L2) * (Real.log 14 + 2 * Real.log L2 - Real.log τ - L2)
        = (τ * L / L2) * (Real.log 14 + 2 * Real.log L2 - Real.log τ) - τ * L := by
          field_simp
      _ ≤ (τ * L / L2) * (ε / τ * L2) - τ * L := by
          have := mul_le_mul_of_nonneg_left hsum ha.le
          linarith
      _ = (ε - τ) * L := by field_simp
  have hbase : 0 < C / k0 := by positivity
  calc (C / k0) ^ k0 = Real.exp (k0 * Real.log (C / k0)) := by
        rw [← Real.log_pow, Real.exp_log (by positivity)]
    _ ≤ Real.exp (k0 * Real.log (14 * L2 ^ 2 / (τ * L))) := by
        apply Real.exp_le_exp.mpr
        exact mul_le_mul_of_nonneg_left (Real.log_le_log hbase hCq) hk0r.le
    _ ≤ Real.exp ((τ * L / L2) * Real.log (14 * L2 ^ 2 / (τ * L))) := by
        apply Real.exp_le_exp.mpr
        exact mul_le_mul_of_nonpos_right hk0 hlogq_neg
    _ ≤ Real.exp ((ε - τ) * L) := Real.exp_le_exp.mpr hlogq_le

/-- **L'esponente del §6.** Per ogni `τ > 0` ed `ε > 0`, definitivamente in `X`, per ogni
`k ≥ τ·log X / log log X`: `#{1 ≤ n ≤ X : ω(n) ≥ k} ≤ X^(1 − τ + ε)`. -/
theorem esponente_omega (τ ε : ℝ) (hτ : 0 < τ) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ k : ℕ, τ * Real.log X / Real.log (Real.log X) ≤ k →
      ((molti X k).card : ℝ) ≤ (X : ℝ) ^ (1 - τ + ε) := by
  rcases le_or_gt τ ε with hle | hlt
  · -- caso banale: l'esponente è almeno 1
    filter_upwards [eventually_ge_atTop 1] with X hX k _
    have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast hX
    calc ((molti X k).card : ℝ) ≤ X := by exact_mod_cast molti_card_le X k
      _ = (X : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (X : ℝ) ^ (1 - τ + ε) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have hL : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hL2 : Tendsto (fun X : ℕ => Real.log (Real.log X)) atTop atTop :=
    Real.tendsto_log_atTop.comp hL
  have hc : 0 < ε / (4 * τ) := by positivity
  have hlo : ∀ᶠ y : ℝ in atTop, Real.log y ≤ ε / (4 * τ) * y := by
    filter_upwards [Real.isLittleO_log_id_atTop.bound hc, eventually_ge_atTop 1] with y hy hy1
    have h0 : 0 ≤ Real.log y := Real.log_nonneg hy1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h0, id_eq, abs_of_nonneg (by linarith)] at hy
    exact hy
  have hc2 : 0 < ε / (2 * τ) := by positivity
  have hcost : ∀ᶠ y : ℝ in atTop, Real.log 14 - Real.log τ ≤ ε / (2 * τ) * y := by
    filter_upwards [eventually_ge_atTop ((Real.log 14 - Real.log τ) / (ε / (2 * τ)))] with y hy
    have := (div_le_iff₀ hc2).mp hy
    linarith
  filter_upwards [eventually_ge_atTop 2, hL2.eventually hlo, hL2.eventually hcost,
    hL2.eventually (eventually_ge_atTop (9 : ℝ))] with X hX h1 h2 h3 k hk
  have hX2 : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have hX0 : (0 : ℝ) < X := by linarith
  have hLpos : 0 < Real.log X := Real.log_pos (by linarith)
  have hL2pos : 0 < Real.log (Real.log X) := by linarith
  have hk0pos : 0 < ⌈τ * Real.log X / Real.log (Real.log X)⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have hk0 := Nat.le_ceil (τ * Real.log X / Real.log (Real.log X))
  have hkk : ⌈τ * Real.log X / Real.log (Real.log X)⌉₊ ≤ k := Nat.ceil_le.mpr hk
  have hJ0 : 0 ≤ Real.log (Nat.log 2 X) :=
    Real.log_nonneg (by exact_mod_cast Nat.log_pos (by norm_num) hX)
  have hC0 : 0 < Real.exp 1 * (1 / 2 + 4 * (1 + Real.log (Nat.log 2 X))) := by positivity
  have hfin := conteggio_omega_finale X _ hk0pos
  have hnuc := nucleo hτ hlt hLpos hL2pos rfl h1 h2 hC0 (costante_le X hX h3) hk0 hk0pos
  calc ((molti X k).card : ℝ)
      ≤ (molti X ⌈τ * Real.log X / Real.log (Real.log X)⌉₊).card := by
        exact_mod_cast card_le_card (molti_anti hkk)
    _ ≤ X * (Real.exp 1 * (1 / 2 + 4 * (1 + Real.log (Nat.log 2 X))) /
          ⌈τ * Real.log X / Real.log (Real.log X)⌉₊) ^ ⌈τ * Real.log X / Real.log (Real.log X)⌉₊ := hfin
    _ ≤ X * Real.exp ((ε - τ) * Real.log X) := mul_le_mul_of_nonneg_left hnuc hX0.le
    _ = (X : ℝ) ^ (1 - τ + ε) := by
        rw [Real.rpow_def_of_pos hX0,
          show Real.log X * (1 - τ + ε) = Real.log X + (ε - τ) * Real.log X by ring,
          Real.exp_add, Real.exp_log hX0]

end Omega22
