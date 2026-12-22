/-
Strato 0 della formalizzazione (18 dicembre 2026, Claude Fable 5.2, con Astra).
Definizioni e lemmi elementari sulla condizione di Korselt generalizzata `p - a ∣ n - b`.
Nessuna ipotesi analitica. Divisibilità in `ℤ`: `0 ∣ x` vale solo per `x = 0`.
-/
module

public import Mathlib

@[expose] public section

set_option autoImplicit false

namespace Korselt

/-- `p - a ∣ n - b` in `ℤ` per ogni primo `p ∣ n`. -/
def Cond (a b : ℤ) (n : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ n → ((p : ℤ) - a) ∣ ((n : ℤ) - b)

/-- Composto senza quadrati. -/
def Composto (n : ℕ) : Prop := Squarefree n ∧ 1 < n ∧ ¬ n.Prime

/-- Numero `(a, b)`-Carmichael (Zheng 2022). -/
def IsAB (a b : ℤ) (n : ℕ) : Prop := Composto n ∧ (n : ℤ) ≠ b ∧ Cond a b n

/-- `a` è una base di Korselt di `n` (Bouallègue–Echi–Pinch 2010). -/
def IsBase (n : ℕ) (a : ℤ) : Prop := a ≠ 0 ∧ (n : ℤ) ≠ a ∧ Cond a a n

/-- Numero di Williams di peso `α` (Echi 2007): `α` e `-α` sono basi di Korselt. -/
def IsWilliams (α n : ℕ) : Prop :=
  0 < α ∧ Composto n ∧ IsBase n (α : ℤ) ∧ IsBase n (-(α : ℤ))

/-- Basta una congruenza modulo un multiplo comune degli scarti. -/
theorem cond_of_dvd {a b : ℤ} {n : ℕ} (L : ℤ)
    (hL : ∀ p : ℕ, p.Prime → p ∣ n → ((p : ℤ) - a) ∣ L) (hn : L ∣ (n : ℤ) - b) : Cond a b n :=
  fun p hp hpn => dvd_trans (hL p hp hpn) hn

/-- Un composto senza quadrati ha un fattore primo dispari. -/
theorem exists_odd_prime_dvd {n : ℕ} (h : Composto n) : ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ p ≠ 2 := by
  obtain ⟨hsq, h1, hnp⟩ := h
  obtain ⟨p, hp, hpn⟩ : ∃ p : ℕ, p.Prime ∧ p ∣ n :=
    ⟨n.minFac, Nat.minFac_prime (by omega), Nat.minFac_dvd n⟩
  obtain ⟨m, rfl⟩ := hpn
  have hm1 : m ≠ 1 := by
    rintro rfl
    exact hnp (by simpa using hp)
  obtain ⟨q, hq, hqm⟩ : ∃ q : ℕ, q.Prime ∧ q ∣ m :=
    ⟨m.minFac, Nat.minFac_prime hm1, Nat.minFac_dvd m⟩
  have hqp : q ≠ p := by
    rintro rfl
    have hqq : q * q ∣ q * m := Nat.mul_dvd_mul_left q hqm
    exact hq.one_lt.ne' (Nat.isUnit_iff.mp (hsq q hqq))
  by_cases h2 : p = 2
  · exact ⟨q, hq, Dvd.dvd.mul_left hqm p, by rw [h2] at hqp; exact hqp⟩
  · exact ⟨p, hp, Dvd.intro m rfl, h2⟩

/-- Parità: se `a` è dispari e `b` è pari, `n` è pari. -/
theorem even_of_odd_even {a b : ℤ} {n : ℕ} (ha : Odd a) (hb : Even b) (h : IsAB a b n) : Even n := by
  obtain ⟨hc, -, hcond⟩ := h
  obtain ⟨p, hp, hpn, hp2⟩ := exists_odd_prime_dvd hc
  have hpodd : Odd (p : ℤ) := by
    have hodd : Odd p := hp.eq_two_or_odd'.resolve_left hp2
    exact_mod_cast hodd
  have h2 : (2 : ℤ) ∣ (p : ℤ) - a := (hpodd.sub_odd ha).two_dvd
  have h3 : (2 : ℤ) ∣ (n : ℤ) - b := dvd_trans h2 (hcond p hp hpn)
  have h4 : (2 : ℤ) ∣ (n : ℤ) := by
    have h5 := dvd_add h3 hb.two_dvd
    simpa using h5
  have h6 : (2 : ℕ) ∣ n := by exact_mod_cast h4
  exact even_iff_two_dvd.mpr h6

/-- Parità: se `a` è pari e `b` è dispari, `n` è dispari. -/
theorem odd_of_even_odd {a b : ℤ} {n : ℕ} (ha : Even a) (hb : Odd b) (h : IsAB a b n) : Odd n := by
  obtain ⟨-, -, hcond⟩ := h
  rw [← Nat.not_even_iff_odd]
  intro hev
  have h2n : (2 : ℕ) ∣ n := hev.two_dvd
  have h1 := hcond 2 Nat.prime_two h2n
  have h2 : (2 : ℤ) ∣ ((2 : ℕ) : ℤ) - a := by
    have he : Even (((2 : ℕ) : ℤ) - a) := by
      have h2e : Even ((2 : ℕ) : ℤ) := by norm_num
      exact h2e.sub ha
    exact he.two_dvd
  have h3 : (2 : ℤ) ∣ (n : ℤ) - b := dvd_trans h2 h1
  have hnz : (2 : ℤ) ∣ (n : ℤ) := by exact_mod_cast h2n
  have hb2 : (2 : ℤ) ∣ b := by
    have h5 := dvd_sub hnz h3
    simpa using h5
  exact (Int.not_even_iff_odd.mpr hb) (even_iff_two_dvd.mpr hb2)

/-- Primo obbligato: se `l ∣ b` e `l ∣ p - a` per un primo `p ∣ n`, allora `l ∣ n`. -/
theorem forced_prime {a b : ℤ} {n p l : ℕ} (h : Cond a b n) (hp : p.Prime) (hpn : p ∣ n)
    (hlb : (l : ℤ) ∣ b) (hlp : (l : ℤ) ∣ (p : ℤ) - a) : l ∣ n := by
  have h1 : (l : ℤ) ∣ (n : ℤ) - b := dvd_trans hlp (h p hp hpn)
  have h2 : (l : ℤ) ∣ (n : ℤ) := by
    have h5 := dvd_add h1 hlb
    simpa using h5
  exact_mod_cast h2

/-- Ostacolo dei quadrati: `l² ∣ b` e `l² ∣ p - a` per un primo `p ∣ n` sono incompatibili con `n` senza quadrati. -/
theorem no_square {a b : ℤ} {n p l : ℕ} (hsq : Squarefree n) (h : Cond a b n) (hp : p.Prime)
    (hpn : p ∣ n) (hl : 1 < l) (hlb : ((l : ℤ) ^ 2) ∣ b) (hlp : ((l : ℤ) ^ 2) ∣ (p : ℤ) - a) : False := by
  have h1 : ((l : ℤ) ^ 2) ∣ (n : ℤ) - b := dvd_trans hlp (h p hp hpn)
  have h2 : ((l : ℤ) ^ 2) ∣ (n : ℤ) := by
    have h5 := dvd_add h1 hlb
    simpa using h5
  have h3 : l * l ∣ n := by
    have h4 : ((l * l : ℕ) : ℤ) ∣ (n : ℤ) := by simpa [pow_two] using h2
    exact_mod_cast h4
  exact hl.ne' (Nat.isUnit_iff.mp (hsq l h3))

/-- Dalla lista dei fattori primi alla condizione. -/
theorem cond_of_factors {a b : ℤ} {n : ℕ} (l : List ℕ) (hprod : l.prod = n)
    (hpr : ∀ p ∈ l, p.Prime) (hdiv : ∀ p ∈ l, ((p : ℤ) - a) ∣ ((n : ℤ) - b)) : Cond a b n := by
  intro p hp hpn
  rw [← hprod] at hpn
  obtain ⟨q, hq, hpq⟩ := (Prime.dvd_prod_iff hp.prime).mp hpn
  have hpq' : p = q := (Nat.prime_dvd_prime_iff_eq hp (hpr q hq)).mp hpq
  subst hpq'
  exact hdiv p hq

/-- Un prodotto di primi distinti è senza quadrati. -/
theorem squarefree_of_factors {n : ℕ} (l : List ℕ) (hprod : l.prod = n)
    (hpr : ∀ p ∈ l, p.Prime) (hnd : l.Nodup) : Squarefree n := by
  have hn : n ≠ 0 := by
    rw [← hprod]
    exact List.prod_ne_zero (fun h0 => Nat.not_prime_zero (hpr 0 h0))
  exact (Nat.squarefree_iff_nodup_primeFactorsList hn).mpr
    ((Nat.primeFactorsList_unique hprod hpr).nodup_iff.mp hnd)

/-- Il controesempio di Astra alla necessità di `mcd(b, a - 2) = 1`: `42 = 2·3·7` per `(5, 6)`. -/
theorem isAB_5_6_42 : IsAB 5 6 42 := by
  have hpr : ∀ p ∈ [2, 3, 7], Nat.Prime p := by
    intro p hp
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> norm_num
  refine ⟨⟨squarefree_of_factors [2, 3, 7] (by norm_num) hpr (by decide), by norm_num, by norm_num⟩,
    by norm_num, cond_of_factors [2, 3, 7] (by norm_num) hpr ?_⟩
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> norm_num

/-- L'esempio della correzione: `102 = 2·3·17` per `(11, 30)`, con `17 ≡ 11 (mod 3)`. -/
theorem isAB_11_30_102 : IsAB 11 30 102 := by
  have hpr : ∀ p ∈ [2, 3, 17], Nat.Prime p := by
    intro p hp
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> norm_num
  refine ⟨⟨squarefree_of_factors [2, 3, 17] (by norm_num) hpr (by decide), by norm_num, by norm_num⟩,
    by norm_num, cond_of_factors [2, 3, 17] (by norm_num) hpr ?_⟩
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> norm_num

/-- Una coppia impossibile: non esiste nessun `n` per `(a, b) = (-1, 12)`. -/
theorem not_isAB_neg1_12 : ¬ ∃ n : ℕ, IsAB (-1) 12 n := by
  rintro ⟨n, h⟩
  have hev : Even n := even_of_odd_even (by decide) (by decide) h
  obtain ⟨hc, -, hcond⟩ := h
  have h3 : 3 ∣ n :=
    forced_prime hcond Nat.prime_two hev.two_dvd (by norm_num) (by norm_num)
  exact no_square hc.1 hcond Nat.prime_three h3 (by norm_num : 1 < 2) (by norm_num) (by norm_num)

/-- Controllo positivo: `231 = 3·7·11` è un numero di Williams di peso `9` (famiglia di Echi). -/
theorem isWilliams_9_231 : IsWilliams 9 231 := by
  have hpr : ∀ p ∈ [3, 7, 11], Nat.Prime p := by
    intro p hp
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> norm_num
  refine ⟨by norm_num, ⟨squarefree_of_factors [3, 7, 11] (by norm_num) hpr (by decide), by norm_num,
    by norm_num⟩, ⟨by norm_num, by norm_num, cond_of_factors [3, 7, 11] (by norm_num) hpr ?_⟩,
    ⟨by norm_num, by norm_num, cond_of_factors [3, 7, 11] (by norm_num) hpr ?_⟩⟩
  · intro p hp
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> norm_num
  · intro p hp
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> norm_num

end Korselt

#print axioms Korselt.even_of_odd_even
#print axioms Korselt.not_isAB_neg1_12
#print axioms Korselt.isAB_11_30_102
#print axioms Korselt.isWilliams_9_231
