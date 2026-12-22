module

public import StrongProducts

@[expose] public section

/-! Counting finite families, keeping the height, the factor count and
the separation between different weights. -/
set_option autoImplicit false
namespace Korselt.Almost
open Finset
variable {Y a q : ℕ} {P s : Finset ℕ}

def Capped (Y a q X l u n : ℕ) : Prop :=
  Strong a n ∧ n ≤ X ∧ l + 1 ≤ n.primeFactors.card ∧
  n.primeFactors.card ≤ u + 1 ∧ q ∈ n.primeFactors ∧ 3*Y < q ∧
  ∀ p ∈ n.primeFactors, p = q ∨ (2 * Y < p ∧ p ≤ 3 * Y)

theorem big_unique {b q' X l u n : ℕ} (h : Capped Y a q X l u n)
    (h' : Capped Y b q' X l u n) : q = q' := by
  rcases h'.2.2.2.2.2.2 q h.2.2.2.2.1 with hq | hq
  · exact hq
  · exact False.elim (h.2.2.2.2.2.1.not_ge hq.2)

theorem Pool.distinct (h : Pool Y a q P) {t : Finset ℕ} (hs : s ⊆ P) (ht : t ⊆ P)
    (he : output q s = output q t) : s = t := by
  have eq := congrArg Nat.primeFactors he
  rw [h.factors hs,h.factors ht] at eq
  have e := congrArg (fun u : Finset ℕ => u.erase q) eq
  simpa only [erase_insert (h.not_mem hs),erase_insert (h.not_mem ht)] using e

theorem Pool.capped (h : Pool Y a q P) {X l u : ℕ} (hs : s ⊆ P)
    (hh : Hit a q s) (hlo : l ≤ s.card) (hhi : s.card ≤ u)
    (hx : q * (3 * Y)^u ≤ X) : Capped Y a q X l u (output q s) := by
  have hY := h.ha
  have ha := h.pos
  have hp : (∏ p ∈ s, p) ≤ (3 * Y)^s.card := by
    calc
      _ ≤ ∏ _p ∈ s, 3 * Y := prod_le_prod (fun p hi => (h.band p (hs hi)).2.2)
      _ = _ := by rw [prod_const]
  have hu := hp.trans (Nat.pow_le_pow_right (by omega : 0 < 3*Y) hhi)
  refine ⟨h.strong hs hh,(Nat.mul_le_mul_left q hu).trans hx,?_⟩
  rw [h.factors hs, card_insert_of_notMem (h.not_mem hs)]
  refine ⟨by omega,by omega,mem_insert_self _ _,h.large,?_⟩
  intro p hi
  exact (mem_insert.mp hi).imp_right fun hh' => (h.band p (hs hh')).2

theorem Pool.family (h : Pool Y a q P) {X l u : ℕ} (A : Finset (Finset ℕ))
    (hA : ∀ s ∈ A, s ⊆ P ∧ Hit a q s ∧ l ≤ s.card ∧ s.card ≤ u)
    (hx : q * (3 * Y)^u ≤ X) :
    ∃ V : Finset ℕ, V.card = A.card ∧ ∀ n ∈ V, Capped Y a q X l u n := by
  refine ⟨A.image (output q), card_image_of_injOn ?_, ?_⟩
  · intro s hs t ht he
    exact h.distinct (hA s hs).1 (hA t ht).1 he
  · intro n hn
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hn
    obtain ⟨h1,h2,h3,h4⟩ := hA s hs
    exact h.capped h1 h2 h3 h4 hx

theorem no_double_count {X l u : ℕ} (A : Finset ℕ) (Q : ℕ → ℕ)
    (V : ℕ → Finset ℕ) (inj : Set.InjOn Q (A : Set ℕ))
    (h : ∀ a ∈ A, ∀ n ∈ V a, Capped Y a (Q a) X l u n) :
    (A.biUnion V).card = ∑ a ∈ A, (V a).card := by
  apply card_biUnion
  intro a ha b hb hne
  exact disjoint_left.mpr fun {n} hn hn' =>
    hne (inj ha hb (big_unique (h a ha n hn) (h b hb n hn')))

#print axioms Pool.family
#print axioms no_double_count
end Korselt.Almost
