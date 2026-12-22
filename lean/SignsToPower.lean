module

public import ColorStrong

@[expose] public section
open Finset
namespace Korselt.Almost
set_option autoImplicit false

theorem signs_to_power {P : Finset ℕ} {a : ℕ}
    (ha : ∀ p ∈ P, a < p)
    (hs : ∀ p ∈ P, ∀ q ∈ P, ∀ t : ℕ, t.Prime → t ≠ 2 → t ∣ p-a → ¬ t ∣ q+a)
    (h2 : ∀ p ∈ P, ∀ q ∈ P, ∀ k : ℕ, 2^k ∣ Bp a p → 2^k ∣ Bp a q →
       p ≡ q [MOD 2^k]) :
    ∀ p ∈ P, ∀ q ∈ P, ∀ t k : ℕ, t.Prime →
      t^k ∣ Bp a p → t^k ∣ Bp a q → p ≡ q [MOD t^k] := by
  intro p hp q hq t k ht htp htq
  by_cases two : t = 2
  · subst t
    exact h2 p hp q hq k htp htq
  by_cases hk : k = 0
  · rw [hk,pow_zero]
    exact Nat.modEq_one
  unfold Bp at htp htq
  rcases ht.dvd_mul.mp ((dvd_pow_self t hk).trans htp) with hm|hh
  · have hpm := hs p hp p hp t ht two hm
    have hqm := hs p hp q hq t ht two hm
    exact ((Nat.modEq_iff_dvd' (ha p hp).le).mpr
      ((ht.coprime_iff_not_dvd.mpr hpm).pow_left k |>.dvd_of_dvd_mul_right htp)).symm.trans
      ((Nat.modEq_iff_dvd' (ha q hq).le).mpr
      ((ht.coprime_iff_not_dvd.mpr hqm).pow_left k |>.dvd_of_dvd_mul_right htq))
  · have hpm : ¬t ∣ p-a := fun hd => hs p hp p hp t ht two hd hh
    have hqm : ¬t ∣ q-a := fun hd => hs q hq p hp t ht two hd hh
    have h1 : t^k ∣ p+a := ((ht.coprime_iff_not_dvd.mpr hpm).pow_left k).dvd_of_dvd_mul_left htp
    have h2' : t^k ∣ q+a := ((ht.coprime_iff_not_dvd.mpr hqm).pow_left k).dvd_of_dvd_mul_left htq
    exact Nat.ModEq.add_right_cancel' a
      (h1.modEq_zero_nat.trans h2'.modEq_zero_nat.symm)

#print axioms signs_to_power
end Korselt.Almost
