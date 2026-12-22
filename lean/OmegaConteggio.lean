module

public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Associated
public import Mathlib.Data.Nat.Cast.Order.Field
public import Mathlib.Analysis.SpecialFunctions.Exponential

@[expose] public section

set_option autoImplicit false

/-!
# Interi con almeno k fattori primi distinti (QUASI_TUTTI_22, §6)

Per ogni X e k:

    k! · #{1 ≤ n ≤ X : ω(n) ≥ k} ≤ X · (Σ_{p ≤ X} 1/p)^k,

e quindi, per k ≥ 1, #{…} ≤ X · (e · Σ_{p ≤ X} 1/p / k)^k.

Prova. Ogni n con ω(n) ≥ k ha almeno k! successioni iniettive (p₁, …, p_k) di suoi fattori primi (le immersioni di
Fin k nei fattori primi sono descFactorial(ω(n), k) ≥ k!). Il prodotto dei termini di una tale successione divide n,
quindi ogni successione iniettiva di primi ≤ X è contata al più ⌊X / p₁⋯p_k⌋ volte. Si scambiano le somme e si
maggiora la somma sulle successioni iniettive con quella su tutte le successioni, che vale (Σ 1/p)^k.

Opus 5.5, 22 dicembre 2026.
-/

namespace Omega22

open Finset

/-- I primi fino a `X`. -/
def primi (X : ℕ) : Finset ℕ := (range (X + 1)).filter Nat.Prime

/-- Gli interi `1 ≤ n ≤ X` con almeno `k` fattori primi distinti. -/
def molti (X k : ℕ) : Finset ℕ := (Ioc 0 X).filter (fun n => k ≤ n.primeFactors.card)

/-- Le successioni di lunghezza `k` di primi `≤ X`. -/
def succ (X k : ℕ) : Finset (Fin k → ℕ) := Fintype.piFinset (fun _ : Fin k => primi X)

/-- Le successioni iniettive di primi `≤ X` i cui termini dividono `n`. -/
def buone (X k n : ℕ) : Finset (Fin k → ℕ) :=
  (succ X k).filter (fun f => Function.Injective f ∧ ∀ j, f j ∣ n)

/-- Ogni `n` con almeno `k` fattori primi distinti ha almeno `k!` successioni buone. -/
theorem fattoriale_le_buone {X k n : ℕ} (hn : n ∈ molti X k) : k.factorial ≤ (buone X k n).card := by
  classical
  rw [molti, mem_filter, mem_Ioc] at hn
  obtain ⟨⟨hn0, hnX⟩, hk⟩ := hn
  let F : (Fin k ↪ n.primeFactors) → (Fin k → ℕ) := fun e j => (e j : ℕ)
  have hF : Function.Injective F := by
    intro e e' h
    ext j
    exact congrFun h j
  have hsub : univ.image F ⊆ buone X k n := by
    intro f hf
    rw [mem_image] at hf
    obtain ⟨e, -, rfl⟩ := hf
    rw [buone, mem_filter, succ, Fintype.mem_piFinset]
    refine ⟨fun j => ?_, fun a b hab => e.injective (Subtype.ext hab), fun j => ?_⟩
    · have hp := Nat.mem_primeFactors.mp (e j).2
      have hle := Nat.le_of_dvd hn0 hp.2.1
      rw [primi, mem_filter, mem_range]
      exact ⟨show (e j : ℕ) < X + 1 by omega, hp.1⟩
    · exact (Nat.mem_primeFactors.mp (e j).2).2.1
  have hcard : (univ.image F).card = (n.primeFactors.card).descFactorial k := by
    rw [card_image_of_injective _ hF, card_univ, Fintype.card_embedding_eq, Fintype.card_fin,
      Fintype.card_coe]
  have hdesc : k.factorial ≤ (n.primeFactors.card).descFactorial k := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.le_mul_of_pos_right _ (Nat.choose_pos hk)
  calc k.factorial ≤ (n.primeFactors.card).descFactorial k := hdesc
    _ = (univ.image F).card := hcard.symm
    _ ≤ (buone X k n).card := card_le_card hsub

/-- Il prodotto dei termini di una successione iniettiva di primi che dividono `n` divide `n`. -/
theorem prodotto_dvd {X k n : ℕ} {f : Fin k → ℕ} (hf : f ∈ succ X k) (hinj : Function.Injective f)
    (hdiv : ∀ j, f j ∣ n) : (∏ j, f j) ∣ n := by
  classical
  have himg : ∏ p ∈ univ.image f, p = ∏ j, f j := prod_image (fun x _ y _ h => hinj h)
  rw [← himg]
  apply prod_primes_dvd n
  · intro p hp
    obtain ⟨j, -, rfl⟩ := mem_image.mp hp
    have hj := (Fintype.mem_piFinset.mp hf) j
    rw [primi, mem_filter] at hj
    exact hj.2.prime
  · intro p hp
    obtain ⟨j, -, rfl⟩ := mem_image.mp hp
    exact hdiv j

/-- Una successione iniettiva di primi è contata al più `⌊X / p₁⋯p_k⌋` volte. -/
theorem conta_multipli {X k : ℕ} {f : Fin k → ℕ} (hf : f ∈ succ X k) (hinj : Function.Injective f) :
    ((molti X k).filter (fun n => ∀ j, f j ∣ n)).card ≤ X / ∏ j, f j := by
  calc ((molti X k).filter (fun n => ∀ j, f j ∣ n)).card
      ≤ ((Ioc 0 X).filter (fun n => (∏ j, f j) ∣ n)).card := by
        apply card_le_card
        intro n hn
        rw [mem_filter] at hn ⊢
        exact ⟨(mem_filter.mp hn.1).1, prodotto_dvd hf hinj hn.2⟩
    _ = X / ∏ j, f j := Nat.Ioc_filter_dvd_card_eq_div X _

/-- Doppio conteggio delle coppie (n, successione buona). -/
theorem doppio_conteggio (X k : ℕ) :
    ∑ n ∈ molti X k, (buone X k n).card =
      ∑ f ∈ (succ X k).filter Function.Injective,
        ((molti X k).filter (fun n => ∀ j, f j ∣ n)).card := by
  classical
  simp only [buone, card_filter]
  conv_lhs => rw [sum_comm]
  rw [sum_filter]
  apply sum_congr rfl
  intro f _
  by_cases h : Function.Injective f
  · simp [h]
  · simp [h]

/-- La somma sulle successioni di `∏ 1/pⱼ` vale `(Σ_{p ≤ X} 1/p)^k`. -/
theorem somma_successioni (X k : ℕ) :
    ∑ f ∈ succ X k, ∏ j, (1 : ℝ) / (f j : ℝ) = (∑ p ∈ primi X, (1 : ℝ) / (p : ℝ)) ^ k := by
  classical
  have h := Finset.prod_univ_sum (fun _ : Fin k => primi X) (fun _ p => (1 : ℝ) / (p : ℝ))
  simp only [prod_const, card_univ, Fintype.card_fin] at h
  rw [succ]
  exact h.symm

/-- **Il maggiorante del §6.** `k! · #{1 ≤ n ≤ X : ω(n) ≥ k} ≤ X · (Σ_{p ≤ X} 1/p)^k`. -/
theorem conteggio_omega (X k : ℕ) :
    (k.factorial : ℝ) * (molti X k).card ≤ X * (∑ p ∈ primi X, (1 : ℝ) / (p : ℝ)) ^ k := by
  classical
  have hA : k.factorial * (molti X k).card ≤ ∑ n ∈ molti X k, (buone X k n).card := by
    rw [mul_comm, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum (fun n hn => fattoriale_le_buone hn)
  have hB : ∑ n ∈ molti X k, (buone X k n).card ≤
      ∑ f ∈ (succ X k).filter Function.Injective, X / ∏ j, f j := by
    rw [doppio_conteggio]
    exact sum_le_sum (fun f hf => conta_multipli (mem_filter.mp hf).1 (mem_filter.mp hf).2)
  have hC : ∑ f ∈ (succ X k).filter Function.Injective, (((X / ∏ j, f j : ℕ)) : ℝ)
      ≤ ∑ f ∈ succ X k, (X : ℝ) * ∏ j, (1 : ℝ) / (f j : ℝ) := by
    calc ∑ f ∈ (succ X k).filter Function.Injective, (((X / ∏ j, f j : ℕ)) : ℝ)
        ≤ ∑ f ∈ (succ X k).filter Function.Injective, (X : ℝ) * ∏ j, (1 : ℝ) / (f j : ℝ) := by
          apply sum_le_sum
          intro f _
          calc (((X / ∏ j, f j : ℕ)) : ℝ) ≤ (X : ℝ) / ((∏ j, f j : ℕ) : ℝ) := Nat.cast_div_le
            _ = (X : ℝ) * ∏ j, (1 : ℝ) / (f j : ℝ) := by
              rw [Nat.cast_prod, div_eq_mul_inv, ← prod_inv_distrib]
              simp only [one_div]
      _ ≤ ∑ f ∈ succ X k, (X : ℝ) * ∏ j, (1 : ℝ) / (f j : ℝ) := by
          apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          intro f _ _
          positivity
  calc (k.factorial : ℝ) * (molti X k).card = ((k.factorial * (molti X k).card : ℕ) : ℝ) := by
        push_cast; ring
    _ ≤ ((∑ f ∈ (succ X k).filter Function.Injective, X / ∏ j, f j : ℕ) : ℝ) := by
        exact_mod_cast hA.trans hB
    _ = ∑ f ∈ (succ X k).filter Function.Injective, (((X / ∏ j, f j : ℕ)) : ℝ) := by
        push_cast; rfl
    _ ≤ ∑ f ∈ succ X k, (X : ℝ) * ∏ j, (1 : ℝ) / (f j : ℝ) := hC
    _ = X * (∑ p ∈ primi X, (1 : ℝ) / (p : ℝ)) ^ k := by
        rw [← mul_sum, somma_successioni]

/-- **Forma esponenziale.** Per `k ≥ 1`: `#{1 ≤ n ≤ X : ω(n) ≥ k} ≤ X · (e · Σ_{p ≤ X} 1/p / k)^k`. -/
theorem conteggio_omega_esp (X k : ℕ) (hk : 0 < k) :
    ((molti X k).card : ℝ) ≤ X * (Real.exp 1 * (∑ p ∈ primi X, (1 : ℝ) / (p : ℝ)) / k) ^ k := by
  have h1 := conteggio_omega X k
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have h2 : (k : ℝ) ^ k / k.factorial ≤ Real.exp k := Real.pow_div_factorial_le_exp _ (by positivity) k
  have hkpos : (0 : ℝ) < (k : ℝ) ^ k := by positivity
  have he : Real.exp (k : ℝ) = Real.exp 1 ^ k := by rw [← Real.exp_nat_mul, mul_one]
  have h3 : (k : ℝ) ^ k ≤ Real.exp 1 ^ k * k.factorial := by
    rw [← he]
    rwa [div_le_iff₀ hf] at h2
  have hc0 : (0 : ℝ) ≤ (molti X k).card := by positivity
  rw [div_pow, mul_pow, ← mul_div_assoc, le_div_iff₀ hkpos]
  calc ((molti X k).card : ℝ) * (k : ℝ) ^ k
      ≤ (molti X k).card * (Real.exp 1 ^ k * k.factorial) := mul_le_mul_of_nonneg_left h3 hc0
    _ = Real.exp 1 ^ k * (k.factorial * (molti X k).card) := by ring
    _ ≤ Real.exp 1 ^ k * (X * (∑ p ∈ primi X, (1 : ℝ) / (p : ℝ)) ^ k) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = X * (Real.exp 1 ^ k * (∑ p ∈ primi X, (1 : ℝ) / (p : ℝ)) ^ k) := by ring

end Omega22
