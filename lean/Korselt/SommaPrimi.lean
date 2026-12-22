/-
Strato 2: dalla stima (D) sulla somma di von Mangoldt alla somma sui soli primi.
Le potenze superiori dei primi si scartano: ciascuna pesa al più `(log x)²`, e si contano a parte.
-/
module

public import Korselt.Ipotesi

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace Korselt

open Finset ArithmeticFunction

/-- Numero degli interi `n ≤ x` che sono potenze di primi ma non primi. -/
noncomputable def potenzeProprie (x : ℝ) : ℕ :=
  ((Finset.Icc 1 ⌊x⌋₊).filter fun n : ℕ => ¬ n.Prime ∧ IsPrimePow n).card

/-- Da un limite `B` sulla somma di von Mangoldt torta al limite sulla somma sui soli primi. -/
theorem somma_sui_primi_le {m : ℕ} (χ : DirichletCharacter ℂ m) (x B : ℝ) (hx : 1 ≤ x)
    (hfull : ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        ((vonMangoldt n : ℝ) : ℂ) * χ (n : ZMod m) * ((Real.log (x / n) : ℝ) : ℂ)‖ ≤ B) :
    ‖∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => n.Prime),
        ((Real.log p : ℝ) : ℂ) * χ (p : ZMod m) * ((Real.log (x / p) : ℝ) : ℂ)‖
      ≤ B + potenzeProprie x * (Real.log x) ^ 2 := by
  obtain ⟨F, hF⟩ : ∃ F : ℕ → ℂ, ∀ n, F n =
      ((vonMangoldt n : ℝ) : ℂ) * χ (n : ZMod m) * ((Real.log (x / n) : ℝ) : ℂ) :=
    ⟨_, fun _ => rfl⟩
  have hx0 : 0 ≤ x := by linarith
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg hx
  have hfull' : ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, F n‖ ≤ B := by
    simpa only [hF] using hfull
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 ⌊x⌋₊) (fun n : ℕ => n.Prime) F
  have hprime : ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => n.Prime),
        ((Real.log p : ℝ) : ℂ) * χ (p : ZMod m) * ((Real.log (x / p) : ℝ) : ℂ)
      = ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => n.Prime), F p := by
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpp : p.Prime := (Finset.mem_filter.mp hp).2
    rw [hF p, vonMangoldt_apply_prime hpp]
  have hterm : ∀ n ∈ Finset.Icc 1 ⌊x⌋₊,
      ‖F n‖ ≤ if IsPrimePow n then (Real.log x) ^ 2 else 0 := by
    intro n hn
    obtain ⟨hn1, hn2⟩ := Finset.mem_Icc.mp hn
    have hnx : (n : ℝ) ≤ x := le_trans (Nat.cast_le.mpr hn2) (Nat.floor_le hx0)
    have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have hn0 : (0 : ℝ) < n := by linarith
    split_ifs with hpw
    · have h1 : ‖F n‖ = vonMangoldt n * ‖χ (n : ZMod m)‖ * |Real.log (x / n)| := by
        rw [hF n, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_of_nonneg vonMangoldt_nonneg]
      rw [h1]
      have h2 : vonMangoldt n ≤ Real.log x :=
        le_trans vonMangoldt_le_log (Real.log_le_log hn0 hnx)
      have h3 : ‖χ (n : ZMod m)‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
      have h4 : 0 ≤ Real.log (x / n) :=
        Real.log_nonneg (by rw [le_div_iff₀ hn0]; linarith)
      have h5 : Real.log (x / n) ≤ Real.log x :=
        Real.log_le_log (div_pos (by linarith) hn0) (div_le_self hx0 hn1')
      rw [abs_of_nonneg h4]
      calc vonMangoldt n * ‖χ (n : ZMod m)‖ * Real.log (x / n)
          ≤ Real.log x * 1 * Real.log x :=
            mul_le_mul (mul_le_mul h2 h3 (norm_nonneg _) hlogx) h5 h4 (by positivity)
        _ = (Real.log x) ^ 2 := by ring
    · have h0 : vonMangoldt n = 0 := vonMangoldt_eq_zero_iff.mpr hpw
      rw [hF n, h0]
      simp
  have hrest : ‖∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => ¬ n.Prime), F n‖ ≤
      potenzeProprie x * (Real.log x) ^ 2 := by
    calc ‖∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => ¬ n.Prime), F n‖
        ≤ ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => ¬ n.Prime), ‖F n‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => ¬ n.Prime),
            (if IsPrimePow n then (Real.log x) ^ 2 else 0) :=
          Finset.sum_le_sum fun n hn => hterm n (Finset.mem_filter.mp hn).1
      _ = potenzeProprie x * (Real.log x) ^ 2 := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Finset.filter_filter]
          rfl
  have heq : ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => n.Prime), F p =
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, F n -
        ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => ¬ n.Prime), F n := by
    rw [← hsplit]
    ring
  rw [hprime, heq]
  calc ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, F n -
        ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => ¬ n.Prime), F n‖
      ≤ ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, F n‖ +
        ‖∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => ¬ n.Prime), F n‖ := norm_sub_le _ _
    _ ≤ B + potenzeProprie x * (Real.log x) ^ 2 := add_le_add hfull' hrest

/-- Conseguenza di (D): la somma sui primi con peso `log p · log (x / p)` torta da un carattere non principale. -/
theorem hypD_primi (hD : Ipotesi.HypD) (σ : ℝ) (hσ : 1 / 2 < σ) (hσ1 : σ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) [NeZero m] (χ : DirichletCharacter ℂ m), χ ≠ 1 →
      ∀ x : ℝ, 1 ≤ x →
        ‖∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => n.Prime),
            ((Real.log p : ℝ) : ℂ) * χ (p : ZMod m) * ((Real.log (x / p) : ℝ) : ℂ)‖
          ≤ C * x ^ σ * Real.log (2 * m) + potenzeProprie x * (Real.log x) ^ 2 := by
  obtain ⟨C, hC, h⟩ := hD σ hσ hσ1
  refine ⟨C, hC, ?_⟩
  intro m _ χ hχ x hx
  exact somma_sui_primi_le χ x _ hx (h m χ hχ x hx)

end Korselt

#print axioms Korselt.somma_sui_primi_le
#print axioms Korselt.hypD_primi
