module

public import DyadicClass

@[expose] public section
namespace Korselt.Almost
open Finset
set_option autoImplicit false
/- Two pigeonhole lemmas from our earlier EstrazioneClasse. -/
theorem classe_numerosa {α β : Type*} [DecidableEq β] (s : Finset α) (t : Finset β) (f : α → β)
    (hf : ∀ x ∈ s, f x ∈ t) (hs : s.Nonempty) :
    ∃ y ∈ t, s.card ≤ t.card * (s.filter (fun x => f x = y)).card := by
  by_contra! h
  have ht : t.Nonempty := by
    obtain ⟨x, hx⟩ := hs
    exact ⟨f x, hf x hx⟩
  have hsum : s.card = ∑ y ∈ t, (s.filter (fun x => f x = y)).card :=
    Finset.card_eq_sum_card_fiberwise
      (fun x hx => Finset.mem_coe.mpr (hf x (Finset.mem_coe.mp hx)))
  have hlt : ∑ y ∈ t, t.card * (s.filter (fun x => f x = y)).card < ∑ _y ∈ t, s.card :=
    Finset.sum_lt_sum_of_nonempty ht h
  rw [← Finset.mul_sum, ← hsum, Finset.sum_const, smul_eq_mul] at hlt
  exact lt_irrefl _ hlt

theorem val_le_log {ℓ n N : ℕ} (hℓ : 2 ≤ ℓ) (hn : n ≠ 0) (hN : n ≤ N) :
    padicValNat ℓ n ≤ Nat.log 2 N := by
  apply Nat.le_log_of_pow_le (by norm_num)
  calc 2 ^ padicValNat ℓ n ≤ ℓ ^ padicValNat ℓ n := Nat.pow_le_pow_left hℓ _
    _ ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) pow_padicValNat_dvd
    _ ≤ N := hN

theorem common_class {a Y w B : ℕ} (ha : 0 < a) (hy : a ≤ Y) (P : Finset ℕ)
    (hne : P.Nonempty)
    (hp : ∀ p ∈ P, p.Prime ∧ 2*Y < p ∧ p ≤ 3*Y)
    (hs : ∀ p ∈ P, ∀ t ∈ (Bp a p).primeFactors, t ≤ B)
    (hw : ∀ p ∈ P, (p-a).primeFactors.card + (p+a).primeFactors.card ≤ w) :
    ∃ T ⊆ P, P.card ≤ (Nat.log 2 (4*Y)+1)^2 * (2^w * T.card) ∧
      ∃ L g : ℕ, 0 < L ∧ L ≤ (12*Y^2)^B ∧ g.Coprime L ∧
      (∀ p ∈ T, Bp a p ∣ L) ∧
      ∀ q : ℕ, q.Prime → 3*Y < q → q ≡ g [MOD L] → Pool Y a q T := by
  let R := range (Nat.log 2 (4*Y)+1)
  let f := fun p : ℕ => (padicValNat 2 (p-a),padicValNat 2 (p+a))
  obtain ⟨e,_,he⟩ := classe_numerosa P (R ×ˢ R) f (by
    intro p h
    have := (hp p h).2
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
      (val_le_log le_rfl (by omega : p-a ≠ 0) (by omega))),mem_range.mpr (Nat.lt_succ_of_le
      (val_le_log le_rfl (by omega : p+a ≠ 0) (by omega)))⟩) hne
  let S := P.filter (fun p => f p = e)
  have sub : S ⊆ P := filter_subset _ _
  have small (p) (h : p ∈ P) : a < p := by have := (hp p h).2; omega
  obtain ⟨T,ht,htc,hsg⟩ := signed_subset ha S
    (fun p h => ⟨(hp p (sub h)).1,small p (sub h)⟩) w (fun p h => hw p (sub h))
  have sub' := ht.trans sub
  refine ⟨T,sub',?_,finite_crt T ha hy (fun p h => hp p (sub' h))
    (fun p h => hs p (sub' h)) (signs_to_power (fun p h => small p (sub' h)) hsg ?_)⟩
  · rw [card_product, ← sq] at he
    simp only [R,card_range] at he
    exact he.trans (Nat.mul_le_mul_left _ htc)
  · intro p h q hq k hd _
    have ef : f p = f q := (mem_filter.mp (ht h)).2.trans (mem_filter.mp (ht hq)).2.symm
    have hc := hp p (sub' h)
    have hodd := hc.1.odd_of_ne_two (by omega)
    have em := congrArg Prod.fst ef
    have ep := congrArg Prod.snd ef
    exact dyadic (small p (sub' h)) (small q (sub' hq)) hodd
      em ep hd

#print axioms common_class
#check @common_class
end Korselt.Almost
