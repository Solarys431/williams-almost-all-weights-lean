module

public import OmegaConteggio
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Harmonic.Bounds

@[expose] public section

set_option autoImplicit false

/-!
# Σ_{p ≤ X} 1/p ≤ 1/2 + 4·(1 + log ⌊log₂ X⌋), e il maggiorante finale del §6

Argomento diadico dal limite di Čebyšëv θ(x) ≤ x·log 4 (`Chebyshev.theta_le_log4_mul_x`). Nel blocco
(2^j, 2^(j+1)] ogni primo porta log p ≥ j·log 2 dentro θ(2^(j+1)) ≤ 2^(j+2)·log 2, quindi i primi del blocco sono
al più 2^(j+2)/j e contribuiscono al più 4/j. Si sommano i blocchi j = 1, …, ⌊log₂ X⌋ con la serie armonica.

Opus 5.5, 22 dicembre 2026.
-/

namespace Omega22

open Finset

/-- **Un blocco diadico.** Se ogni elemento di `T` è un primo in `(2^j, 2^(j+1)]` con `j ≥ 1`, allora
`Σ_{p ∈ T} 1/p ≤ 4/j`. -/
theorem blocco_diadico {T : Finset ℕ} {j : ℕ} (hj : 1 ≤ j)
    (hT : ∀ p ∈ T, p.Prime ∧ 2 ^ j < p ∧ p ≤ 2 ^ (j + 1)) :
    ∑ p ∈ T, (1 : ℝ) / (p : ℝ) ≤ 4 / j := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have h2j : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  -- (i) ogni termine è al più 1/2^j
  have hi : ∑ p ∈ T, (1 : ℝ) / (p : ℝ) ≤ T.card * (1 / (2 : ℝ) ^ j) := by
    rw [← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro p hp
    have hlt : (2 : ℝ) ^ j < p := by exact_mod_cast (hT p hp).2.1
    exact one_div_le_one_div_of_le h2j hlt.le
  -- (ii) il blocco sta dentro θ(2^(j+1))
  have hsub : T ⊆ (Ioc 0 ⌊(2 : ℝ) ^ (j + 1)⌋₊).filter Nat.Prime := by
    intro p hp
    obtain ⟨hpr, -, hle⟩ := hT p hp
    rw [mem_filter, mem_Ioc]
    refine ⟨⟨hpr.pos, ?_⟩, hpr⟩
    rw [show ((2 : ℝ) ^ (j + 1)) = ((2 ^ (j + 1) : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast]
    exact hle
  have hii : (T.card : ℝ) * (j * Real.log 2) ≤ Real.log 4 * (2 : ℝ) ^ (j + 1) := by
    calc (T.card : ℝ) * (j * Real.log 2) = ∑ _p ∈ T, (j : ℝ) * Real.log 2 := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ T, Real.log (p : ℝ) := by
          apply sum_le_sum
          intro p hp
          have hlt : (2 : ℝ) ^ j ≤ p := by exact_mod_cast (hT p hp).2.1.le
          calc (j : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ j) := by rw [Real.log_pow]
            _ ≤ Real.log (p : ℝ) := Real.log_le_log h2j hlt
      _ ≤ ∑ p ∈ (Ioc 0 ⌊(2 : ℝ) ^ (j + 1)⌋₊).filter Nat.Prime, Real.log (p : ℝ) := by
          apply sum_le_sum_of_subset_of_nonneg hsub
          intro p _ _
          exact Real.log_natCast_nonneg p
      _ = Chebyshev.theta ((2 : ℝ) ^ (j + 1)) := by rw [Chebyshev.theta]
      _ ≤ Real.log 4 * (2 : ℝ) ^ (j + 1) := Chebyshev.theta_le_log4_mul_x (by positivity)
  -- (iii) quindi #T · j ≤ 2^(j+2)
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hiii : (T.card : ℝ) * j ≤ 4 * (2 : ℝ) ^ j := by
    rw [hlog4] at hii
    have h : (T.card : ℝ) * j * Real.log 2 ≤ (4 * (2 : ℝ) ^ j) * Real.log 2 := by
      calc (T.card : ℝ) * j * Real.log 2 = (T.card : ℝ) * (j * Real.log 2) := by ring
        _ ≤ 2 * Real.log 2 * (2 : ℝ) ^ (j + 1) := hii
        _ = (4 * (2 : ℝ) ^ j) * Real.log 2 := by ring
    exact le_of_mul_le_mul_right h hlog2
  -- (iv) conclusione
  calc ∑ p ∈ T, (1 : ℝ) / (p : ℝ) ≤ T.card * (1 / (2 : ℝ) ^ j) := hi
    _ = (T.card : ℝ) * j / (j * (2 : ℝ) ^ j) := by field_simp
    _ ≤ 4 * (2 : ℝ) ^ j / (j * (2 : ℝ) ^ j) := by gcongr
    _ = 4 / j := by field_simp

/-- **Somma degli inversi dei primi.** `Σ_{p ≤ X} 1/p ≤ 1/2 + 4·(1 + log ⌊log₂ X⌋)`. -/
theorem somma_inversi_primi (X : ℕ) :
    ∑ p ∈ primi X, (1 : ℝ) / (p : ℝ) ≤ 1 / 2 + 4 * (1 + Real.log (Nat.log 2 X)) := by
  classical
  rw [← sum_filter_add_sum_filter_not (primi X) (fun p => 3 ≤ p)]
  -- i primi minori di 3: solo 2
  have hpiccoli : ∑ p ∈ (primi X).filter (fun p => ¬ 3 ≤ p), (1 : ℝ) / (p : ℝ) ≤ 1 / 2 := by
    have hsub : (primi X).filter (fun p => ¬ 3 ≤ p) ⊆ {2} := by
      intro p hp
      rw [mem_filter, primi, mem_filter] at hp
      have h2 := hp.1.2.two_le
      rw [mem_singleton]
      omega
    calc ∑ p ∈ (primi X).filter (fun p => ¬ 3 ≤ p), (1 : ℝ) / (p : ℝ)
        ≤ ∑ p ∈ ({2} : Finset ℕ), (1 : ℝ) / (p : ℝ) := by
          apply sum_le_sum_of_subset_of_nonneg hsub
          intro p _ _
          positivity
      _ = 1 / 2 := by simp
  -- i primi da 3 in su, per blocchi diadici
  have hgrandi : ∑ p ∈ (primi X).filter (fun p => 3 ≤ p), (1 : ℝ) / (p : ℝ)
      ≤ 4 * (1 + Real.log (Nat.log 2 X)) := by
    set J := Nat.log 2 X with hJ
    have hmaps : ∀ p ∈ (primi X).filter (fun p => 3 ≤ p), Nat.log 2 (p - 1) ∈ Icc 1 J := by
      intro p hp
      rw [mem_filter, primi, mem_filter, mem_range] at hp
      rw [mem_Icc]
      exact ⟨Nat.log_pos (by norm_num) (by omega), Nat.log_mono_right (by omega)⟩
    rw [← sum_fiberwise_of_maps_to hmaps]
    calc ∑ j ∈ Icc 1 J, ∑ p ∈ (primi X).filter (fun p => 3 ≤ p) with Nat.log 2 (p - 1) = j,
          (1 : ℝ) / (p : ℝ)
        ≤ ∑ j ∈ Icc 1 J, (4 : ℝ) / j := by
          apply sum_le_sum
          intro j hj
          have hj1 : 1 ≤ j := (mem_Icc.mp hj).1
          apply blocco_diadico hj1
          intro p hp
          rw [mem_filter, mem_filter, primi, mem_filter, mem_range] at hp
          obtain ⟨⟨⟨-, hpr⟩, h3⟩, hlog⟩ := hp
          have hne : p - 1 ≠ 0 := by omega
          have hlo := Nat.pow_log_le_self 2 hne
          have hhi := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (p - 1)
          rw [hlog] at hlo hhi
          refine ⟨hpr, by omega, ?_⟩
          rw [Nat.succ_eq_add_one] at hhi
          omega
      _ = 4 * (harmonic J : ℝ) := by
          rw [harmonic_eq_sum_Icc]
          push_cast
          rw [mul_sum]
          apply sum_congr rfl
          intro j _
          rw [div_eq_mul_inv]
      _ ≤ 4 * (1 + Real.log J) := by
          have := harmonic_le_one_add_log J
          linarith
  linarith

/-- **Il maggiorante finale del §6, esplicito.** Per `k ≥ 1`:
`#{1 ≤ n ≤ X : ω(n) ≥ k} ≤ X · (e · (1/2 + 4·(1 + log ⌊log₂ X⌋)) / k)^k`. -/
theorem conteggio_omega_finale (X k : ℕ) (hk : 0 < k) :
    ((molti X k).card : ℝ) ≤
      X * (Real.exp 1 * (1 / 2 + 4 * (1 + Real.log (Nat.log 2 X))) / k) ^ k := by
  have h := conteggio_omega_esp X k hk
  have hS0 : (0 : ℝ) ≤ ∑ p ∈ primi X, (1 : ℝ) / (p : ℝ) := by
    apply sum_nonneg; intro p _; positivity
  have hS := somma_inversi_primi X
  refine h.trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply pow_le_pow_left₀ (by positivity)
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_left hS (Real.exp_pos 1).le

end Omega22
