module

public import MergePower

@[expose] public section
namespace Korselt.Almost
open Finset
set_option autoImplicit false

def Bp (a p : ℕ) := (p-a)*(p+a)

theorem square_class {a p : ℕ} (ha : 0 < a) (hp : p.Prime) (hlt : a < p) :
    0 < Bp a p ∧ p.Coprime (Bp a p) := by
  refine ⟨Nat.mul_pos (by omega) (by omega),hp.coprime_iff_not_dvd.mpr ?_⟩
  intro h
  rcases hp.dvd_mul.mp h with h | h
  · have := Nat.le_of_dvd (by omega) h
    omega
  · have := Nat.le_of_dvd ha ((Nat.dvd_add_right (dvd_refl p)).mp h)
    omega

theorem finite_crt (P : Finset ℕ) {Y a B : ℕ} (ha : 0 < a)
    (hy : a ≤ Y) (hp : ∀ p ∈ P, p.Prime ∧ 2*Y < p ∧ p ≤ 3*Y)
    (hs : ∀ p ∈ P, ∀ t ∈ (Bp a p).primeFactors, t ≤ B)
    (hc : ∀ p ∈ P, ∀ q ∈ P, ∀ t k : ℕ, t.Prime →
      t^k ∣ Bp a p → t^k ∣ Bp a q → p ≡ q [MOD t^k]) :
    ∃ L g : ℕ, 0 < L ∧ L ≤ (12*Y^2)^B ∧ g.Coprime L ∧
      (∀ p ∈ P, Bp a p ∣ L) ∧
      ∀ q : ℕ, q.Prime → 3*Y < q → q ≡ g [MOD L] → Pool Y a q P := by
  have hb (p : ℕ) (h : p ∈ P) := square_class ha (hp p h).1 (by have := (hp p h).2; omega)
  obtain ⟨hpos,g,hg,hr⟩ := merge_power P (Bp a) hb hc
  refine ⟨P.lcm (Bp a),g,hpos,?_,hg,fun _ h => dvd_lcm h,?_⟩
  · apply liscio_limitato hpos.ne' (by
      have : 0 < Y := by omega
      exact Nat.one_le_iff_ne_zero.mpr (by positivity))
    intro t k ht hk htL
    obtain ⟨p,hp',hd⟩ := potenza_dvd_finset_lcm ht hk _ _ htL
    refine ⟨hs p hp' t (ht.mem_primeFactors ((dvd_pow_self t hk.ne').trans hd)
        (hb p hp').1.ne'), (Nat.le_of_dvd (hb p hp').1 hd).trans ?_⟩
    have := (hp p hp').2
    exact (Nat.mul_le_mul (by omega : p-a ≤ 3*Y) (by omega : p+a ≤ 4*Y)).trans
      (le_of_eq (by ring))
  · intro q hq hlarge hres
    refine ⟨ha,hy,hq,hlarge,hp,?_⟩
    intro p h
    have he := Nat.modEq_iff_dvd.mp (((hres.of_dvd (dvd_lcm h)).trans (hr p h)).symm)
    have hpa : a ≤ p := by have := (hp p h).2; omega
    simpa only [Bp,modulus,Nat.cast_mul,Nat.cast_add,Nat.cast_sub hpa] using he

#print axioms finite_crt
end Korselt.Almost
