module

public import FiniteLCM

@[expose] public section
open Finset
namespace Korselt.Almost
set_option autoImplicit false

theorem merge_power (P : Finset ℕ) (B : ℕ → ℕ)
    (hB : ∀ p ∈ P, 0 < B p ∧ Nat.Coprime p (B p))
    (hco : ∀ p ∈ P, ∀ q ∈ P, ∀ t k : ℕ, t.Prime →
      t^k ∣ B p → t^k ∣ B q → p ≡ q [MOD t^k]) :
    0 < P.lcm B ∧ ∃ g : ℕ, Nat.Coprime g (P.lcm B) ∧
      ∀ p ∈ P, g ≡ p [MOD B p] := by
  classical
  let L := P.lcm B
  have hn : L ≠ 0 := by
    simp only [L,Ne,Finset.lcm_eq_zero_iff]
    exact fun ⟨p,hp,h⟩ => (hB p hp).1.ne' h
  have each (t : ℕ) (ht : t ∈ L.primeFactors) :
      ∃ p ∈ P, t ^ L.factorization t ∣ B p := by
    have h := Nat.prime_of_mem_primeFactors ht
    exact potenza_dvd_finset_lcm h (h.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors ht))
      P B (Nat.ordProj_dvd L t)
  choose! r hr using each
  obtain ⟨g,hg⟩ := Nat.chineseRemainderOfFinset r (fun t => t^L.factorization t)
    L.primeFactors (fun t ht => pow_ne_zero _ (Nat.prime_of_mem_primeFactors ht).ne_zero)
    (fun _ hi _ hj hne => Nat.coprime_pow_primes _ _
      (Nat.prime_of_mem_primeFactors hi) (Nat.prime_of_mem_primeFactors hj) hne)
  have H (p : ℕ) (hp : p ∈ P) : g ≡ p [MOD B p] := by
    rw [Nat.modEq_iff_dvd, Int.natCast_dvd, Nat.dvd_iff_prime_pow_dvd_dvd]
    intro t k ht htp
    by_cases hk : k = 0
    · simp [hk]
    have htl : t^k ∣ L := htp.trans (Finset.dvd_lcm hp)
    have hmem := ht.mem_primeFactors ((dvd_pow_self t hk).trans htl) hn
    have d := pow_dvd_pow t ((ht.pow_dvd_iff_le_factorization hn).mp htl)
    rw [← Int.natCast_dvd, ← Nat.modEq_iff_dvd]
    exact ((hg t hmem).of_dvd d).trans (hco _ (hr t hmem).1 p hp t k ht
      (d.trans (hr t hmem).2) htp)
  exact ⟨Nat.pos_of_ne_zero hn,g,by
    apply Nat.coprime_of_dvd
    intro t ht hd hl
    have mem := ht.mem_primeFactors hl hn
    let p := r t
    obtain ⟨hp,hpt⟩ := hr t mem
    have d := (dvd_pow_self t (ht.factorization_pos_of_dvd hn hl).ne').trans hpt
    have hg' := (H p hp).of_dvd d
    have ht' := Nat.modEq_zero_iff_dvd.mp (hg'.symm.trans hd.modEq_zero_nat)
    exact (Nat.not_coprime_of_dvd_of_dvd ht.one_lt ht' d) (hB p hp).2,H⟩

#print axioms merge_power
end Korselt.Almost
