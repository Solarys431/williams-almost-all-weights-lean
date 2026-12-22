module

public import StrongProducts
public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.Data.Nat.Factorization.LCM

@[expose] public section

/- Finite LCM lemmas from our earlier ValutazioniEsatte and IngressoAritmetico. -/
namespace Korselt.Almost
open Finset
set_option autoImplicit false

/-- Una potenza di un primo divide un mcm se e solo se divide uno dei due numeri. -/
theorem potenza_primo_dvd_lcm {ℓ : ℕ} (hℓ : ℓ.Prime) (k u v : ℕ) :
    ℓ ^ k ∣ Nat.lcm u v ↔ ℓ ^ k ∣ u ∨ ℓ ^ k ∣ v := by
  constructor
  · intro h
    rcases Nat.eq_zero_or_pos u with hu | hu
    · left
      rw [hu]
      exact dvd_zero _
    rcases Nat.eq_zero_or_pos v with hv | hv
    · right
      rw [hv]
      exact dvd_zero _
    have hl : Nat.lcm u v ≠ 0 := Nat.lcm_ne_zero hu.ne' hv.ne'
    rw [hℓ.pow_dvd_iff_le_factorization hl, Nat.factorization_lcm hu.ne' hv.ne',
      Finsupp.sup_apply, le_sup_iff] at h
    rcases h with h | h
    · left
      exact (hℓ.pow_dvd_iff_le_factorization hu.ne').mpr h
    · right
      exact (hℓ.pow_dvd_iff_le_factorization hv.ne').mpr h
  · rintro (h | h)
    · exact h.trans (Nat.dvd_lcm_left u v)
    · exact h.trans (Nat.dvd_lcm_right u v)
/-- Una potenza positiva di un primo che divide il mcm di una famiglia divide un membro. -/
theorem potenza_dvd_finset_lcm {ι : Type*} [DecidableEq ι] {ℓ : ℕ} (hℓ : ℓ.Prime) {k : ℕ}
    (hk : 0 < k) (s : Finset ι) (f : ι → ℕ) (h : ℓ ^ k ∣ s.lcm f) : ∃ i ∈ s, ℓ ^ k ∣ f i := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.lcm_empty] at h
    have h1 : ℓ ^ k = 1 := Nat.dvd_one.mp h
    have h2 : ℓ ≤ ℓ ^ k := le_self_pow hℓ.one_lt.le hk.ne'
    have h3 := hℓ.two_le
    omega
  | @insert i s _ ih =>
    rw [Finset.lcm_insert] at h
    rcases (potenza_primo_dvd_lcm hℓ k (f i) (s.lcm f)).mp h with h1 | h1
    · exact ⟨i, Finset.mem_insert_self i s, h1⟩
    · obtain ⟨j, hj, hjd⟩ := ih h1
      exact ⟨j, Finset.mem_insert_of_mem hj, hjd⟩

/-- Un numero non nullo i cui primi sono ≤ B e le cui potenze di primi sono ≤ K è al più K^B. -/
theorem liscio_limitato {N B K : ℕ} (hN : N ≠ 0) (hK : 1 ≤ K)
    (h : ∀ ℓ k : ℕ, ℓ.Prime → 0 < k → ℓ ^ k ∣ N → ℓ ≤ B ∧ ℓ ^ k ≤ K) : N ≤ K ^ B := by
  have hsub : N.primeFactors ⊆ Finset.Icc 1 B := by
    intro ℓ hℓ
    have hp := Nat.prime_of_mem_primeFactors hℓ
    have hd := Nat.dvd_of_mem_primeFactors hℓ
    have hB := (h ℓ 1 hp Nat.one_pos (by rwa [pow_one])).1
    exact Finset.mem_Icc.mpr ⟨hp.one_lt.le, hB⟩
  have hcard : N.primeFactors.card ≤ B := by
    calc N.primeFactors.card ≤ (Finset.Icc 1 B).card := Finset.card_le_card hsub
      _ = B := by simp
  have hprod : ∏ ℓ ∈ N.primeFactors, ℓ ^ N.factorization ℓ = N :=
    Nat.prod_factorization_pow_eq_self hN
  calc N = ∏ ℓ ∈ N.primeFactors, ℓ ^ N.factorization ℓ := hprod.symm
    _ ≤ K ^ N.primeFactors.card := Finset.prod_le_pow_card _ _ _ (fun ℓ hℓ => by
        have hp := Nat.prime_of_mem_primeFactors hℓ
        have hd := Nat.dvd_of_mem_primeFactors hℓ
        have hpos : 0 < N.factorization ℓ := hp.factorization_pos_of_dvd hN hd
        exact (h ℓ _ hp hpos (Nat.ordProj_dvd N ℓ)).2)
    _ ≤ K ^ B := Nat.pow_le_pow_right hK hcard

#print axioms liscio_limitato
end Korselt.Almost
