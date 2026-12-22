module

public import Korselt.Base

@[expose] public section

/-! A deterministic certificate for the strengthened two-sign condition.
No bound on the parity of the weight is needed. -/
set_option autoImplicit false
namespace Korselt.Almost
open Finset

def modulus (p a : ℕ) : ℤ := ((p : ℤ) - a) * ((p : ℤ) + a)

def Strong (a n : ℕ) : Prop :=
  IsWilliams a n ∧ a.Coprime n ∧ Odd n.primeFactors.card ∧
  ∀ p ∈ n.primeFactors, a < p ∧ modulus p a ∣ (n : ℤ) - p

def output (q : ℕ) (s : Finset ℕ) := q * ∏ p ∈ s, p

structure Pool (Y a q : ℕ) (P : Finset ℕ) : Prop where
  pos : 0 < a
  ha : a ≤ Y
  prime : q.Prime
  large : 3 * Y < q
  band : ∀ p ∈ P, p.Prime ∧ 2 * Y < p ∧ p ≤ 3 * Y
  common : ∀ p ∈ P, modulus p a ∣ (q : ℤ) - p

def Hit (a q : ℕ) (s : Finset ℕ) : Prop :=
  s.Nonempty ∧ Even s.card ∧ modulus q a ∣ ((∏ p ∈ s, p : ℕ) : ℤ) - 1

variable {Y a q : ℕ} {P s : Finset ℕ}

theorem mod_transfer {p : ℕ} (h : modulus p a ∣ (q : ℤ) - p) :
    modulus p a ∣ modulus q a := by
  obtain ⟨k,hk⟩ := h
  refine ⟨1 + k * ((q:ℤ)+p), ?_⟩
  rw [mul_add, mul_one, ← mul_assoc, ← hk]
  unfold modulus
  ring

theorem Pool.not_mem (h : Pool Y a q P) (hs : s ⊆ P) : q ∉ s := by
  intro hi
  exact h.large.not_ge (h.band _ (hs hi)).2.2

theorem Pool.all_primes (h : Pool Y a q P) (hs : s ⊆ P) :
    ∀ p ∈ insert q s, Nat.Prime p ∧ a < p := by
  intro p hp
  rcases mem_insert.mp hp with rfl | hi
  · have := h.large
    have := h.ha
    exact ⟨h.prime, by omega⟩
  · obtain ⟨hp',hl,-⟩ := h.band _ (hs hi)
    have := h.ha
    exact ⟨hp',by omega⟩

theorem Pool.factors (h : Pool Y a q P) (hs : s ⊆ P) :
    (output q s).primeFactors = insert q s := by
  have he : output q s = ∏ p ∈ insert q s, p :=
    (prod_insert (f := fun p : ℕ => p) (h.not_mem hs)).symm
  rw [he]
  exact Nat.primeFactors_prod fun p hp => (h.all_primes hs p hp).1

theorem Pool.strong (h : Pool Y a q P) (hs : s ⊆ P) (hh : Hit a q s) :
    Strong a (output q s) := by
  have hp := h.all_primes hs
  have hf := h.factors hs
  have hc : (output q s).primeFactors.card = s.card + 1 := by
    rw [hf,card_insert_of_notMem (h.not_mem hs)]
  have hspos := card_pos.mpr hh.1
  have he : output q s = ∏ p ∈ insert q s, p :=
    (prod_insert (f := fun p : ℕ => p) (h.not_mem hs)).symm
  have hcomp : Composto (output q s) := by
    refine ⟨squarefree_of_factors (insert q s).toList ?_ ?_ (nodup_toList _),
      Nat.nonempty_primeFactors.mp (card_pos.mp (by omega)), ?_⟩
    · rw [prod_toList]
      exact he.symm
    · exact fun p hmem => (hp p (mem_toList.mp hmem)).1
    · intro hpr
      rw [hpr.primeFactors,card_singleton] at hc
      omega
  have hcop : a.Coprime (output q s) := by
    rw [he]
    apply Nat.coprime_prod_right_iff.mpr
    intro p hi
    rw [Nat.coprime_comm,(hp p hi).1.coprime_iff_not_dvd]
    exact Nat.not_dvd_of_pos_of_lt h.pos (hp p hi).2
  have hq : modulus q a ∣ (output q s : ℤ) - q := by
    unfold output
    rw [Nat.cast_mul, ← mul_sub_one]
    exact dvd_mul_of_dvd_right hh.2.2 _
  have full : ∀ p ∈ (output q s).primeFactors, a < p ∧
      modulus p a ∣ (output q s : ℤ) - p := by
    rw [hf]
    intro p hi
    refine ⟨(hp p hi).2,?_⟩
    rcases mem_insert.mp hi with rfl | hi'
    · exact hq
    · have h0 := h.common p (hs hi')
      simpa only [sub_add_sub_cancel] using dvd_add ((mod_transfer h0).trans hq) h0
  have hn : (output q s : ℤ) ≠ a := by
    intro e
    have ee : output q s = a := by exact_mod_cast e
    rw [← ee,Nat.coprime_self] at hcop
    exact hcomp.2.1.ne' hcop
  have ha := h.pos
  refine ⟨⟨ha,hcomp,⟨by omega,hn,?_⟩,⟨by omega,by omega,?_⟩⟩,hcop,?_,full⟩
  · intro p hpr hd
    have hl := (full p (hpr.mem_primeFactors hd hcomp.1.ne_zero)).2
    have hm := (dvd_mul_right ((p:ℤ)-a) ((p:ℤ)+a)).trans hl
    simpa only [sub_add_sub_cancel] using dvd_add hm (dvd_refl ((p:ℤ)-a))
  · intro p hpr hd
    have hl := (full p (hpr.mem_primeFactors hd hcomp.1.ne_zero)).2
    have hm := (dvd_mul_left ((p:ℤ)+a) ((p:ℤ)-a)).trans hl
    rw [sub_neg_eq_add, sub_neg_eq_add]
    simpa only [← add_assoc,sub_add_cancel] using dvd_add hm (dvd_refl ((p:ℤ)+a))
  · obtain ⟨j,hj⟩ := hh.2.1
    exact ⟨j,by omega⟩

#print axioms mod_transfer
#print axioms Pool.strong
end Korselt.Almost
