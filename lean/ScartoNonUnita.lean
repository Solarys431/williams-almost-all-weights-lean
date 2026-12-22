module

public import StrongProducts

@[expose] public section

set_option autoImplicit false

/-!
# Pruning: lo scarto dei primi non invertibili modulo `q² − a²`

Per un serbatoio `Pool Y a q T` si toglie da `T` ogni primo che divide `M = q² − a²` e si tiene
`T' = {p ∈ T : (p, M) = 1}`. Allora:

* `T'` è ancora un `Pool` e ogni suo elemento è un'unità modulo `M` (`pool_unita`, `unita_zmod`), e
  `modulus q a = M` come intero (`modulus_eq`);
* ne cadono pochi: `(#T − #T')·log(2Y) ≤ 2·log q` (`scarto_card`);
* la metà resta, con un margine esplicito: se `4·log q ≤ #T·log(2Y)`, allora `#T ≤ 2·#T'` (`meta_conservata`);
  con la stima di `Pruning`, `log q ≤ C·Y^θ·log Y`, basta `4·C·Y^θ ≤ #T` (`meta_crt`).

La prova: i primi tolti sono distinti, maggiori di `2Y` e dividono `M`, quindi
`(2Y)^#tolti ≤ ∏ tolti ≤ M < q²`.

Opus 5.5, 22 dicembre 2026.
-/

noncomputable section
namespace Korselt.Almost.Scarto

open Finset Real Korselt.Almost

/-- I primi del serbatoio invertibili modulo `q² − a²`. -/
def unita (q a : ℕ) (T : Finset ℕ) : Finset ℕ :=
  T.filter (fun p => Nat.Coprime p (q ^ 2 - a ^ 2))

/-- I primi del serbatoio che dividono `q² − a²`. -/
def tolti (q a : ℕ) (T : Finset ℕ) : Finset ℕ :=
  T.filter (fun p => ¬ Nat.Coprime p (q ^ 2 - a ^ 2))

theorem unita_sub (q a : ℕ) (T : Finset ℕ) : unita q a T ⊆ T := filter_subset _ _

theorem unita_add_tolti (q a : ℕ) (T : Finset ℕ) :
    (unita q a T).card + (tolti q a T).card = T.card :=
  card_filter_add_card_filter_not _

/-- Un sottoinsieme di un serbatoio è un serbatoio. -/
theorem pool_sub {Y a q : ℕ} {T S : Finset ℕ} (h : Pool Y a q T) (hS : S ⊆ T) : Pool Y a q S :=
  ⟨h.pos, h.ha, h.prime, h.large, fun p hp => h.band p (hS hp), fun p hp => h.common p (hS hp)⟩

/-- Il serbatoio ripulito è ancora un serbatoio. -/
theorem pool_unita {Y a q : ℕ} {T : Finset ℕ} (h : Pool Y a q T) : Pool Y a q (unita q a T) :=
  pool_sub h (unita_sub q a T)

/-- `a < q` nel serbatoio. -/
theorem a_lt_q {Y a q : ℕ} {T : Finset ℕ} (h : Pool Y a q T) : a < q := by
  have := h.ha
  have := h.large
  omega

/-- `modulus q a = q² − a²` come intero. -/
theorem modulus_eq {Y a q : ℕ} {T : Finset ℕ} (h : Pool Y a q T) :
    modulus q a = ((q ^ 2 - a ^ 2 : ℕ) : ℤ) := by
  have hle : a ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left (a_lt_q h).le 2
  rw [Nat.cast_sub hle, modulus]
  push_cast
  ring

/-- Ogni primo rimasto è un'unità modulo `q² − a²`. -/
theorem unita_zmod {q a : ℕ} {T : Finset ℕ} {p : ℕ} (hp : p ∈ unita q a T) :
    IsUnit ((p : ℕ) : ZMod (q ^ 2 - a ^ 2)) :=
  (ZMod.isUnit_iff_coprime p (q ^ 2 - a ^ 2)).mpr (mem_filter.mp hp).2

/-- Il cuore: `(2Y)^#tolti ≤ q²`. -/
theorem potenza_tolti {Y a q : ℕ} {T : Finset ℕ} (h : Pool Y a q T) :
    (2 * Y) ^ (tolti q a T).card ≤ q ^ 2 := by
  have hdvd : ∀ p ∈ tolti q a T, p ∣ q ^ 2 - a ^ 2 := by
    intro p hp
    obtain ⟨hT, hnc⟩ := mem_filter.mp hp
    by_contra hnd
    exact hnc (((h.band p hT).1.coprime_iff_not_dvd).mpr hnd)
  have hprime : ∀ p ∈ tolti q a T, Prime p := fun p hp =>
    (h.band p (mem_filter.mp hp).1).1.prime
  have hprod : ∏ p ∈ tolti q a T, p ∣ q ^ 2 - a ^ 2 :=
    Finset.prod_primes_dvd _ hprime hdvd
  have hM : 0 < q ^ 2 - a ^ 2 :=
    Nat.sub_pos_of_lt (Nat.pow_lt_pow_left (a_lt_q h) (by norm_num))
  have hpow : (2 * Y) ^ (tolti q a T).card ≤ ∏ p ∈ tolti q a T, p :=
    Finset.pow_card_le_prod _ (fun p => p) _ (fun p hp => (h.band p (mem_filter.mp hp).1).2.1.le)
  exact hpow.trans ((Nat.le_of_dvd hM hprod).trans (Nat.sub_le _ _))

/-- **Ne cadono pochi.** `(#T − #T')·log(2Y) ≤ 2·log q`, per `Y ≥ 1`. -/
theorem scarto_card {Y a q : ℕ} {T : Finset ℕ} (h : Pool Y a q T) (hY : 1 ≤ Y) :
    ((T.card : ℝ) - (unita q a T).card) * Real.log (2 * Y) ≤ 2 * Real.log q := by
  have hc : ((T.card : ℝ) - (unita q a T).card) = (tolti q a T).card := by
    have := unita_add_tolti q a T
    have h' : ((unita q a T).card : ℝ) + (tolti q a T).card = T.card := by exact_mod_cast this
    linarith
  have hreal : ((2 : ℝ) * Y) ^ (tolti q a T).card ≤ (q : ℝ) ^ 2 := by
    exact_mod_cast potenza_tolti h
  have hY2 : (0 : ℝ) < 2 * Y := by
    have : (1 : ℝ) ≤ Y := by exact_mod_cast hY
    linarith
  have hlog := Real.log_le_log (pow_pos hY2 _) hreal
  rw [Real.log_pow, Real.log_pow] at hlog
  rw [hc]
  push_cast at hlog
  linarith

/-- **La metà resta**, sotto il margine esplicito `4·log q ≤ #T·log(2Y)`. -/
theorem meta_conservata {Y a q : ℕ} {T : Finset ℕ} (h : Pool Y a q T) (hY : 1 ≤ Y)
    (hmargine : 4 * Real.log q ≤ T.card * Real.log (2 * Y)) :
    (T.card : ℝ) ≤ 2 * (unita q a T).card := by
  have hs := scarto_card h hY
  have hl : 0 < Real.log (2 * (Y : ℝ)) := by
    have : (1 : ℝ) ≤ Y := by exact_mod_cast hY
    exact Real.log_pos (by linarith)
  have hm : ((T.card : ℝ) - (unita q a T).card) * Real.log (2 * Y) ≤
      ((T.card : ℝ) / 2) * Real.log (2 * Y) := by
    nlinarith
  have := le_of_mul_le_mul_right hm hl
  linarith

/-- **La metà resta, con la stima di `Pruning`.** Se `log q ≤ C·Y^θ·log Y` e `4·C·Y^θ ≤ #T`,
allora `#T ≤ 2·#T'`. Il segno di `C` non è un'ipotesi: segue da `log q > 0`. -/
theorem meta_crt {Y a q : ℕ} {T : Finset ℕ} {C θ : ℝ} (h : Pool Y a q T) (hY : 1 ≤ Y)
    (hq : Real.log q ≤ C * (Y : ℝ) ^ θ * Real.log Y) (hT : 4 * C * (Y : ℝ) ^ θ ≤ T.card) :
    (T.card : ℝ) ≤ 2 * (unita q a T).card := by
  apply meta_conservata h hY
  have hY1 : (1 : ℝ) ≤ Y := by exact_mod_cast hY
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast h.prime.two_le
  have hlq : 0 < Real.log q := Real.log_pos (by linarith)
  have hlY : 0 ≤ Real.log Y := Real.log_nonneg hY1
  have hCY : 0 < C * (Y : ℝ) ^ θ := by
    by_contra hneg
    push Not at hneg
    have : C * (Y : ℝ) ^ θ * Real.log Y ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hneg hlY
    linarith
  have hlY2 : Real.log Y ≤ Real.log (2 * (Y : ℝ)) :=
    Real.log_le_log (by linarith) (by linarith)
  have hl2 : 0 ≤ Real.log (2 * (Y : ℝ)) := Real.log_nonneg (by linarith)
  calc 4 * Real.log q ≤ 4 * (C * (Y : ℝ) ^ θ * Real.log Y) := by linarith
    _ ≤ 4 * (C * (Y : ℝ) ^ θ * Real.log (2 * Y)) := by
        have := mul_le_mul_of_nonneg_left hlY2 hCY.le
        linarith
    _ = (4 * C * (Y : ℝ) ^ θ) * Real.log (2 * Y) := by ring
    _ ≤ T.card * Real.log (2 * Y) := mul_le_mul_of_nonneg_right hT hl2

/-- **Il pacchetto per `Pruning`.** Da un serbatoio si ottiene un sottoserbatoio di unità modulo
`modulus q a`, che ha perso al più `2·log q / log(2Y)` primi. -/
theorem scarto {Y a q : ℕ} {T : Finset ℕ} (h : Pool Y a q T) (hY : 1 ≤ Y) :
    ∃ T' : Finset ℕ, T' ⊆ T ∧ Pool Y a q T' ∧
      modulus q a = ((q ^ 2 - a ^ 2 : ℕ) : ℤ) ∧
      (∀ p ∈ T', IsUnit ((p : ℕ) : ZMod (q ^ 2 - a ^ 2))) ∧
      ((T.card : ℝ) - T'.card) * Real.log (2 * Y) ≤ 2 * Real.log q :=
  ⟨unita q a T, unita_sub q a T, pool_unita h, modulus_eq h, fun _ hp => unita_zmod hp,
    scarto_card h hY⟩

end Korselt.Almost.Scarto

#print axioms Korselt.Almost.Scarto.meta_crt
#print axioms Korselt.Almost.Scarto.scarto
