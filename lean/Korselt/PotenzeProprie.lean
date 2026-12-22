/-
Strato 2: le potenze di primi non prime fino a `x` sono al più `√x · log₂ x`.
Chiude il termine d'errore di `somma_sui_primi_le`.
-/
module

public import Korselt.SommaPrimi

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace Korselt

open Finset

theorem potenzeProprie_le (x : ℝ) : potenzeProprie x ≤ Nat.sqrt ⌊x⌋₊ * Nat.log 2 ⌊x⌋₊ := by
  unfold potenzeProprie
  generalize ⌊x⌋₊ = N
  have key : ∀ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => ¬ n.Prime ∧ IsPrimePow n),
      ∃ p k : ℕ, p.Prime ∧ 2 ≤ k ∧ n = p ^ k ∧ p ^ k ≤ N := by
    intro n hn
    obtain ⟨hn1, hnp, hpw⟩ := Finset.mem_filter.mp hn
    obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).mp hpw
    refine ⟨p, k, hp, ?_, rfl, (Finset.mem_Icc.mp hn1).2⟩
    by_contra hlt
    have hk1 : k = 1 := by omega
    apply hnp
    rw [hk1, pow_one]
    exact hp
  calc ((Finset.Icc 1 N).filter (fun n : ℕ => ¬ n.Prime ∧ IsPrimePow n)).card
      ≤ (Finset.Icc 1 (Nat.sqrt N) ×ˢ Finset.Icc 2 (Nat.log 2 N)).card := by
        refine Finset.card_le_card_of_injOn (fun n : ℕ => (n.minFac, Nat.log n.minFac n)) ?_ ?_
        · intro n hn
          obtain ⟨p, k, hp, hk, rfl, hle⟩ := key n (Finset.mem_coe.mp hn)
          have hmf : (p ^ k).minFac = p := hp.pow_minFac (by omega)
          have hlog : Nat.log p (p ^ k) = k := Nat.log_pow hp.one_lt k
          refine Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨?_, ?_⟩)
          · show (p ^ k).minFac ∈ Finset.Icc 1 (Nat.sqrt N)
            rw [hmf, Finset.mem_Icc]
            refine ⟨hp.one_le, Nat.le_sqrt.mpr ?_⟩
            calc p * p = p ^ 2 := by ring
              _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk
              _ ≤ N := hle
          · show Nat.log (p ^ k).minFac (p ^ k) ∈ Finset.Icc 2 (Nat.log 2 N)
            rw [hmf, hlog, Finset.mem_Icc]
            refine ⟨hk, Nat.le_log_of_pow_le (by norm_num) ?_⟩
            exact le_trans (Nat.pow_le_pow_left hp.two_le k) hle
        · intro n hn n' hn' h
          obtain ⟨p, k, hp, hk, rfl, -⟩ := key n (Finset.mem_coe.mp hn)
          obtain ⟨q, j, hq, hj, rfl, -⟩ := key n' (Finset.mem_coe.mp hn')
          have h1 : (p ^ k).minFac = p := hp.pow_minFac (by omega)
          have h2 : (q ^ j).minFac = q := hq.pow_minFac (by omega)
          have h3 : Nat.log p (p ^ k) = k := Nat.log_pow hp.one_lt k
          have h4 : Nat.log q (q ^ j) = j := Nat.log_pow hq.one_lt j
          simp only [Prod.mk.injEq, h1, h2, h3, h4] at h
          rw [h.1, h.2]
    _ = Nat.sqrt N * (Nat.log 2 N - 1) := by
        have e1 : Nat.sqrt N + 1 - 1 = Nat.sqrt N := by omega
        have e2 : Nat.log 2 N + 1 - 2 = Nat.log 2 N - 1 := by omega
        rw [Finset.card_product, Nat.card_Icc, Nat.card_Icc, e1, e2]
    _ ≤ Nat.sqrt N * Nat.log 2 N := Nat.mul_le_mul_left _ (Nat.sub_le _ _)

/-- Forma reale: le potenze proprie fino a `x` sono al più `√x · log x / log 2`. -/
theorem potenzeProprie_le_real (x : ℝ) (hx : 1 ≤ x) :
    (potenzeProprie x : ℝ) ≤ Real.sqrt x * (Real.log x / Real.log 2) := by
  have hx0 : 0 ≤ x := by linarith
  have hN : ((⌊x⌋₊ : ℕ) : ℝ) ≤ x := Nat.floor_le hx0
  have hN1 : ⌊x⌋₊ ≠ 0 := (Nat.floor_pos.mpr hx).ne'
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hs : ((Nat.sqrt ⌊x⌋₊ : ℕ) : ℝ) ≤ Real.sqrt x := by
    have hsq : ((Nat.sqrt ⌊x⌋₊ : ℕ) : ℝ) ^ 2 ≤ x := by
      have h1 : Nat.sqrt ⌊x⌋₊ ^ 2 ≤ ⌊x⌋₊ := Nat.sqrt_le' _
      have h2 : ((Nat.sqrt ⌊x⌋₊ ^ 2 : ℕ) : ℝ) ≤ ((⌊x⌋₊ : ℕ) : ℝ) := Nat.cast_le.mpr h1
      push_cast at h2
      linarith
    calc ((Nat.sqrt ⌊x⌋₊ : ℕ) : ℝ) = Real.sqrt (((Nat.sqrt ⌊x⌋₊ : ℕ) : ℝ) ^ 2) :=
          (Real.sqrt_sq (Nat.cast_nonneg _)).symm
      _ ≤ Real.sqrt x := Real.sqrt_le_sqrt hsq
  have hl : ((Nat.log 2 ⌊x⌋₊ : ℕ) : ℝ) ≤ Real.log x / Real.log 2 := by
    rw [le_div_iff₀ hlog2]
    have h1 : 2 ^ Nat.log 2 ⌊x⌋₊ ≤ ⌊x⌋₊ := Nat.pow_log_le_self 2 hN1
    have h2 : ((2 ^ Nat.log 2 ⌊x⌋₊ : ℕ) : ℝ) ≤ x := le_trans (Nat.cast_le.mpr h1) hN
    push_cast at h2
    have h3 := Real.log_le_log (by positivity) h2
    rw [Real.log_pow] at h3
    exact h3
  have h := potenzeProprie_le x
  have hc : (potenzeProprie x : ℝ) ≤ ((Nat.sqrt ⌊x⌋₊ * Nat.log 2 ⌊x⌋₊ : ℕ) : ℝ) :=
    Nat.cast_le.mpr h
  push_cast at hc
  exact le_trans hc (mul_le_mul hs hl (Nat.cast_nonneg _) (Real.sqrt_nonneg _))

/-- Conseguenza di (D) con l'errore esplicito: la somma sui primi con peso `log p · log (x / p)`,
torta da un carattere non principale, è al più `C x^σ log (2m) + √x (log x)³ / log 2`. -/
theorem hypD_primi_esplicito (hD : Ipotesi.HypD) (σ : ℝ) (hσ : 1 / 2 < σ) (hσ1 : σ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) [NeZero m] (χ : DirichletCharacter ℂ m), χ ≠ 1 →
      ∀ x : ℝ, 1 ≤ x →
        ‖∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => n.Prime),
            ((Real.log p : ℝ) : ℂ) * χ (p : ZMod m) * ((Real.log (x / p) : ℝ) : ℂ)‖
          ≤ C * x ^ σ * Real.log (2 * m) + Real.sqrt x * (Real.log x) ^ 3 / Real.log 2 := by
  obtain ⟨C, hC, h⟩ := hypD_primi hD σ hσ hσ1
  refine ⟨C, hC, ?_⟩
  intro m _ χ hχ x hx
  have h1 := h m χ hχ x hx
  have h2 := potenzeProprie_le_real x hx
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg hx
  have h3 : (potenzeProprie x : ℝ) * (Real.log x) ^ 2 ≤
      Real.sqrt x * (Real.log x / Real.log 2) * (Real.log x) ^ 2 :=
    mul_le_mul_of_nonneg_right h2 (by positivity)
  have h4 : Real.sqrt x * (Real.log x / Real.log 2) * (Real.log x) ^ 2 =
      Real.sqrt x * (Real.log x) ^ 3 / Real.log 2 := by ring
  linarith

end Korselt

#print axioms Korselt.potenzeProprie_le
#print axioms Korselt.potenzeProprie_le_real
#print axioms Korselt.hypD_primi_esplicito
