/-
Strato 2: i primi fra `n` e `2n` in forma quantitativa.
È l'argomento di Erdős per il postulato di Bertrand, come in `Mathlib/NumberTheory/Bertrand.lean`,
con una differenza: lì si suppone che in `(n, 2n]` non ci siano primi, qui li si conta.
Risultato: `(2/5) n ≤ #primi in (n, 2n] · log (2n)` per `n ≥ 10^9`. Nessuna ipotesi analitica.
-/
module

public import Mathlib

@[expose] public section

set_option autoImplicit false

namespace Korselt

open Nat

/-- Quanti primi stanno in `(n, 2n]`. -/
def primiDiadici (n : ℕ) : ℕ := ((Finset.Ioc n (2 * n)).filter Nat.Prime).card

/-- Il binomiale centrale è al più `(2n)^√(2n) · 4^(2n/3) · (2n)^(#primi in (n, 2n])`. -/
theorem centralBinom_le_diadici (n : ℕ) (n_large : 2 < n) :
    centralBinom n ≤ (2 * n) ^ sqrt (2 * n) * 4 ^ (2 * n / 3) * (2 * n) ^ primiDiadici n := by
  have n_pos : 0 < n := by omega
  have n2_pos : 1 ≤ 2 * n := by omega
  let f : ℕ → ℕ := fun x => x ^ n.centralBinom.factorization x
  have hprod : ∏ x ∈ Finset.range (2 * n + 1), f x = centralBinom n :=
    n.prod_pow_factorization_centralBinom
  rw [← hprod,
    ← Finset.prod_filter_mul_prod_filter_not (Finset.range (2 * n + 1)) (· ≤ 2 * n / 3)]
  apply Nat.mul_le_mul
  · -- i primi fino a 2n/3: come in Mathlib
    have hfilt : (Finset.range (2 * n + 1)).filter (· ≤ 2 * n / 3) =
        Finset.range (2 * n / 3 + 1) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hfilt]
    let S := (Finset.range (2 * n / 3 + 1)).filter Nat.Prime
    have hS : ∏ x ∈ S, f x = ∏ x ∈ Finset.range (2 * n / 3 + 1), f x := by
      refine Finset.prod_filter_of_ne fun p _ h => ?_
      contrapose h; dsimp only [f]
      rw [factorization_eq_zero_of_not_prime n.centralBinom h, _root_.pow_zero]
    rw [← hS, ← Finset.prod_filter_mul_prod_filter_not S (· ≤ sqrt (2 * n))]
    apply Nat.mul_le_mul
    · refine (Finset.prod_le_prod fun p _ => (?_ : f p ≤ 2 * n)).trans ?_
      · exact pow_factorization_choose_le (mul_pos two_pos n_pos)
      have hc : (Finset.Icc 1 (sqrt (2 * n))).card = sqrt (2 * n) := by
        rw [card_Icc, Nat.add_sub_cancel]
      rw [Finset.prod_const]
      refine pow_right_mono₀ n2_pos ((Finset.card_le_card fun x hx => ?_).trans hc.le)
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.1 h1).2.one_lt.le, h2⟩
    · refine le_trans ?_ (primorial_le_four_pow (2 * n / 3))
      refine (Finset.prod_le_prod fun p hp => (?_ : f p ≤ p)).trans ?_
      · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
        refine (pow_right_mono₀ (Finset.mem_filter.1 h1).2.one_lt.le ?_).trans (pow_one p).le
        exact Nat.factorization_choose_le_one (sqrt_lt'.mp <| not_le.1 h2)
      refine Finset.prod_le_prod_of_subset_of_one_le (Finset.filter_subset _ _) ?_
      exact fun p hp _ => (Finset.mem_filter.1 hp).2.one_lt.le
  · -- sopra 2n/3: fino a n niente, fra n e 2n ogni primo pesa al più 2n
    have h1 : ∏ x ∈ (Finset.range (2 * n + 1)).filter (fun x => ¬ x ≤ 2 * n / 3), f x ≤
        ∏ x ∈ (Finset.range (2 * n + 1)).filter (fun x => ¬ x ≤ 2 * n / 3),
          (if (Nat.Prime x ∧ n < x) then 2 * n else 1) := by
      refine Finset.prod_le_prod fun x hx => ?_
      obtain ⟨_, hx2⟩ := Finset.mem_filter.1 hx
      dsimp only [f]
      by_cases hp : Nat.Prime x
      · by_cases hxn : n < x
        · rw [ite_eq_left ⟨hp, hxn⟩]
          exact pow_factorization_choose_le (mul_pos two_pos n_pos)
        · rw [ite_eq_right (fun h => hxn h.2)]
          have h3 : 2 * n < 3 * x := by omega
          rw [factorization_centralBinom_of_two_mul_self_lt_three_mul n_large (by omega) h3,
            _root_.pow_zero]
      · rw [ite_eq_right (fun h => hp h.1), factorization_eq_zero_of_not_prime _ hp, _root_.pow_zero]
    refine h1.trans ?_
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    refine pow_right_mono₀ n2_pos (Finset.card_le_card fun x hx => ?_)
    obtain ⟨hx1, hx2, hx3⟩ := Finset.mem_filter.1 hx
    obtain ⟨hx4, _⟩ := Finset.mem_filter.1 hx1
    have hx5 := Finset.mem_range.1 hx4
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hx3, by omega⟩, hx2⟩

/-- I primi fra `n` e `2n`: `(2/5) n ≤ #primi · log (2n)` per `n ≥ 10^9`. -/
theorem primi_diadici (n : ℕ) (hn : 1000000000 ≤ n) :
    (2 / 5 : ℝ) * n ≤ (primiDiadici n : ℝ) * Real.log (2 * n) := by
  have hA := centralBinom_le_diadici n (by omega)
  have hB := Nat.four_pow_lt_mul_centralBinom n (by omega)
  have hC : 4 ^ n < n * ((2 * n) ^ sqrt (2 * n) * 4 ^ (2 * n / 3) * (2 * n) ^ primiDiadici n) :=
    lt_of_lt_of_le hB (Nat.mul_le_mul_left n hA)
  have hb := Nat.sqrt_le' (2 * n)
  have ha := Nat.lt_succ_sqrt' (2 * n)
  generalize sqrt (2 * n) = s at hC ha hb
  generalize primiDiadici n = P at hC ⊢
  have hnr : (1000000000 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have h2n0 : (0 : ℝ) < 2 * (n : ℝ) := by linarith
  have hCr : (4 : ℝ) ^ n <
      (n : ℝ) * ((2 * (n : ℝ)) ^ s * 4 ^ (2 * n / 3) * (2 * (n : ℝ)) ^ P) := by
    exact_mod_cast hC
  have hlog := Real.log_lt_log (by positivity) hCr
  rw [Real.log_pow, Real.log_mul hn0.ne' (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow] at hlog
  -- hlog : n · log 4 < log n + (s · log (2n) + (2n/3) · log 4 + P · log (2n))
  have hl2 := Real.log_two_gt_d9
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have hl4 : (1386 / 1000 : ℝ) ≤ Real.log 4 := by
    rw [h4]
    linarith
  have hdiv : ((2 * n / 3 : ℕ) : ℝ) ≤ 2 * (n : ℝ) / 3 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 3)]
    exact_mod_cast Nat.div_mul_le_self (2 * n) 3
  have hlogn : Real.log (n : ℝ) ≤ Real.log (2 * (n : ℝ)) :=
    Real.log_le_log hn0 (by linarith)
  -- w = s + 1
  have hw0 : (0 : ℝ) < (s : ℝ) + 1 := by positivity
  have ha' : 2 * (n : ℝ) < ((s : ℝ) + 1) ^ 2 := by exact_mod_cast ha
  have hb' : (s : ℝ) ^ 2 ≤ 2 * (n : ℝ) := by exact_mod_cast hb
  have hw2 : ((s : ℝ) + 1) ^ 2 ≤ 2 * (n : ℝ) + 2 * ((s : ℝ) + 1) := by nlinarith
  have hwn : 20000 * ((s : ℝ) + 1) ≤ n := by
    by_contra hc
    have hc1 : (n : ℝ) < 20000 * ((s : ℝ) + 1) := not_le.mp hc
    have hw_lt : (s : ℝ) + 1 < 40002 := by
      by_contra hc2
      have hc3 : (40002 : ℝ) ≤ (s : ℝ) + 1 := not_lt.mp hc2
      nlinarith [mul_le_mul_of_nonneg_right hc3 hw0.le]
    linarith
  have hlogw : Real.log ((s : ℝ) + 1) ≤ ((s : ℝ) + 1) / 200 + 200 := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hw0 (by norm_num : (0 : ℝ) < 200))
    rw [Real.log_div hw0.ne' (by norm_num)] at h1
    have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 200)
    linarith
  have hL : Real.log (2 * (n : ℝ)) ≤ ((s : ℝ) + 1) / 100 + 400 := by
    have h1 : Real.log (2 * (n : ℝ)) ≤ Real.log (((s : ℝ) + 1) ^ 2) :=
      Real.log_le_log h2n0 ha'.le
    rw [Real.log_pow] at h1
    push_cast at h1
    linarith
  have hwL : ((s : ℝ) + 1) * Real.log (2 * (n : ℝ)) ≤ n / 20 := by
    have h1 := mul_le_mul_of_nonneg_left hL hw0.le
    nlinarith
  have hlog40 : 0 ≤ Real.log 4 := by linarith
  have f1 : ((2 * n / 3 : ℕ) : ℝ) * Real.log 4 ≤ (2 * (n : ℝ) / 3) * Real.log 4 :=
    mul_le_mul_of_nonneg_right hdiv hlog40
  have f2 : (n : ℝ) * (1386 / 1000) ≤ n * Real.log 4 := mul_le_mul_of_nonneg_left hl4 hn0.le
  nlinarith

end Korselt

#print axioms Korselt.centralBinom_le_diadici
#print axioms Korselt.primi_diadici
