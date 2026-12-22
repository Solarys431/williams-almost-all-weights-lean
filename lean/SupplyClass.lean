module

public import CommonClass
public import Endpoint

@[expose] public section
namespace Korselt.Almost
open Finset Filter Real
noncomputable section
set_option autoImplicit false
/- Estimates from our earlier PerditaColorazione, applied with X=2Y. -/
/-- (Ω) c^ω(n) ≤ c^c · n. -/
theorem omega_piccola (c : ℕ) (hc : 1 ≤ c) {n : ℕ} (hn : n ≠ 0) :
    c ^ n.primeFactors.card ≤ c ^ c * n := by
  have hsplit : (n.primeFactors.filter (fun p => c ≤ p)).card +
      (n.primeFactors.filter (fun p => ¬ c ≤ p)).card = n.primeFactors.card :=
    Finset.card_filter_add_card_filter_not _
  have hsmall : (n.primeFactors.filter (fun p => ¬ c ≤ p)).card ≤ c := by
    calc (n.primeFactors.filter (fun p => ¬ c ≤ p)).card ≤ (Finset.range c).card :=
          Finset.card_le_card (fun p hp =>
            Finset.mem_range.mpr (Nat.lt_of_not_ge (Finset.mem_filter.mp hp).2))
      _ = c := Finset.card_range c
  have hbig : c ^ (n.primeFactors.filter (fun p => c ≤ p)).card ≤
      ∏ p ∈ n.primeFactors.filter (fun p => c ≤ p), p := by
    calc c ^ (n.primeFactors.filter (fun p => c ≤ p)).card
        = ∏ _p ∈ n.primeFactors.filter (fun p => c ≤ p), c := by rw [Finset.prod_const]
      _ ≤ ∏ p ∈ n.primeFactors.filter (fun p => c ≤ p), p :=
          Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _)
            (fun p hp => (Finset.mem_filter.mp hp).2)
  have hprod : ∏ p ∈ n.primeFactors.filter (fun p => c ≤ p), p ≤ n := by
    have h1 : ∏ p ∈ n.primeFactors.filter (fun p => c ≤ p), p ∣ ∏ p ∈ n.primeFactors, p :=
      Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
    exact Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (h1.trans (Nat.prod_primeFactors_dvd n))
  calc c ^ n.primeFactors.card
      = c ^ (n.primeFactors.filter (fun p => c ≤ p)).card *
          c ^ (n.primeFactors.filter (fun p => ¬ c ≤ p)).card := by rw [← hsplit, pow_add]
    _ ≤ n * c ^ c := Nat.mul_le_mul (hbig.trans hprod) (Nat.pow_le_pow_right hc hsmall)
    _ = c ^ c * n := Nat.mul_comm _ _

/-- La perdita della colorazione su una famiglia: un w comune con (2^w)^q ≤ C_q² · 8X². -/
theorem perdita_colorazione (q : ℕ) {a X : ℕ} (P : Finset ℕ) (hP : P.Nonempty)
    (hr : ∀ p ∈ P, a < p ∧ p ≤ 2 * X) :
    ∃ w : ℕ, (∀ p ∈ P, (p - a).primeFactors.card + (p + a).primeFactors.card ≤ w) ∧
      (2 ^ w) ^ q ≤ ((2 ^ q) ^ (2 ^ q)) ^ 2 * (8 * X ^ 2) := by
  obtain ⟨p₀, hp₀, hmax⟩ := Finset.exists_max_image P
    (fun p => (p - a).primeFactors.card + (p + a).primeFactors.card) hP
  refine ⟨(p₀ - a).primeFactors.card + (p₀ + a).primeFactors.card, hmax, ?_⟩
  obtain ⟨h1, h2⟩ := hr p₀ hp₀
  have hc : 1 ≤ 2 ^ q := Nat.one_le_two_pow
  have hm := omega_piccola (2 ^ q) hc (n := p₀ - a) (by omega)
  have hpl := omega_piccola (2 ^ q) hc (n := p₀ + a) (by omega)
  have hsize : (p₀ - a) * (p₀ + a) ≤ 8 * X ^ 2 := by
    calc (p₀ - a) * (p₀ + a) ≤ (2 * X) * (4 * X) := Nat.mul_le_mul (by omega) (by omega)
      _ = 8 * X ^ 2 := by ring
  calc (2 ^ ((p₀ - a).primeFactors.card + (p₀ + a).primeFactors.card)) ^ q
      = (2 ^ q) ^ (p₀ - a).primeFactors.card * (2 ^ q) ^ (p₀ + a).primeFactors.card := by
        rw [← pow_mul, Nat.mul_comm, pow_mul, pow_add]
    _ ≤ ((2 ^ q) ^ (2 ^ q) * (p₀ - a)) * ((2 ^ q) ^ (2 ^ q) * (p₀ + a)) := Nat.mul_le_mul hm hpl
    _ = ((2 ^ q) ^ (2 ^ q)) ^ 2 * ((p₀ - a) * (p₀ + a)) := by ring
    _ ≤ ((2 ^ q) ^ (2 ^ q)) ^ 2 * (8 * X ^ 2) := Nat.mul_le_mul_left _ hsize

theorem compatible {c z : ℝ} {a Y : ℕ} (h : a ∈ Icc 1 Y) (hc : 0 < c)
    (he : Eligible Y a z (c*Y)) (k : ℕ) :
    ∃ T ⊆ supply Y a z, ∃ w L g : ℕ,
      (2^w)^k ≤ ((2^k)^(2^k))^2 * (8*(2*Y)^2) ∧
      (supply Y a z).card ≤ (Nat.log 2 (4*Y)+1)^2 * (2^w * T.card) ∧
      0 < L ∧ L ≤ (12*Y^2)^⌊z⌋₊ ∧ g.Coprime L ∧
      (∀ p ∈ T, Bp a p ∣ L) ∧
      ∀ q : ℕ, q.Prime → 3*Y < q → q ≡ g [MOD L] → Pool Y a q T := by
  obtain ⟨ha,hy⟩ := mem_Icc.mp h
  have hn : (supply Y a z).Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty] at hn
    have hh : 0 < c * (Y:ℝ) / 2 := by
      have : 0 < Y := by omega
      positivity
    unfold Eligible at he
    rw [hn,card_empty,Nat.cast_zero,zero_mul] at he
    exact hh.not_ge he
  have hp (p) (hh : p ∈ supply Y a z) : p.Prime ∧ 2*Y < p ∧ p ≤ 3*Y := by
    obtain ⟨hb,hp⟩ := mem_filter.mp (mem_filter.mp hh).1
    exact ⟨hp,mem_Ioc.mp hb⟩
  obtain ⟨w,hw,hc'⟩ := perdita_colorazione k (a:=a) (X:=2*Y) _ hn
    (by intro p hh; have := hp p hh; omega)
  have hs : ∀ p ∈ supply Y a z, ∀ t ∈ (Bp a p).primeFactors, t ≤ ⌊z⌋₊ :=
    fun p h t ht => Nat.le_floor ((mem_filter.mp h).2 t ht)
  obtain ⟨T,ht,hcard,L,g,hL,hb,hg,hd,hq⟩ := common_class ha hy _ hn hp hs hw
  exact ⟨T,ht,w,L,g,hc',hcard,hL,hb,hg,hd,hq⟩

#print axioms compatible
#check @compatible
end
end Korselt.Almost
