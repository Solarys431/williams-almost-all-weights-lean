module

public import SignsToPower

@[expose] public section
namespace Korselt.Almost
open Finset
set_option autoImplicit false

theorem extra_bit {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hv : padicValNat 2 x = padicValNat 2 y) :
    x ≡ y [MOD 2^(padicValNat 2 x + 1)] := by
  let e := padicValNat 2 x
  have rep (n : ℕ) (hn : n ≠ 0) (he : padicValNat 2 n = e) :
      n ≡ 2^e [MOD 2^(e+1)] := by
    have d : 2^e ∣ n := by rw [← he]; exact pow_padicValNat_dvd
    have nd : ¬2^(e+1) ∣ n := by rw [← he]; exact pow_succ_padicValNat_not_dvd hn
    obtain ⟨u,hu⟩ := d
    have hu2 : ¬ 2 ∣ u := fun h => nd (by rw [hu,pow_succ]; exact Nat.mul_dvd_mul_left _ h)
    have hmod : u ≡ 1 [MOD 2] := by
      rw [Nat.dvd_iff_mod_eq_zero] at hu2
      change u % 2 = 1
      omega
    rw [hu,pow_succ]
    simpa only [mul_one] using hmod.mul_left' (2^e)
  exact (rep x hx rfl).trans (rep y hy hv.symm).symm

theorem dyadic {a p q k : ℕ} (hap : a < p) (haq : a < q) (hp : Odd p)
    (hm : padicValNat 2 (p-a) = padicValNat 2 (q-a))
    (hs : padicValNat 2 (p+a) = padicValNat 2 (q+a))
    (hk : 2^k ∣ Bp a p) : p ≡ q [MOD 2^k] := by
  have he : padicValNat 2 (p-a) ≤ 1 ∨ padicValNat 2 (p+a) ≤ 1 := by
    by_contra! h
    have h1 : 2^2 ∣ p-a := (padicValNat_dvd_iff_le (by omega : p-a ≠ 0)).mpr h.1
    have h2 : 2^2 ∣ p+a := (padicValNat_dvd_iff_le (by omega : p+a ≠ 0)).mpr h.2
    have h3 := Nat.odd_iff.mp hp
    norm_num at h1 h2
    omega
  have hd := (padicValNat_dvd_iff_le (by unfold Bp; exact Nat.mul_ne_zero (by omega) (by omega) : Bp a p ≠ 0)).mp hk
  rw [Bp,padicValNat.mul (by omega) (by omega)] at hd
  rcases he with h|h
  · have hh := extra_bit (by omega) (by omega) hs
    exact Nat.ModEq.add_right_cancel' a (hh.of_dvd (pow_dvd_pow _ (by omega)))
  · have hh := (extra_bit (by omega) (by omega) hm).add_right a
    rw [Nat.sub_add_cancel hap.le,Nat.sub_add_cancel haq.le] at hh
    exact hh.of_dvd (pow_dvd_pow _ (by omega))

#print axioms dyadic
#print axioms extra_bit
end Korselt.Almost
