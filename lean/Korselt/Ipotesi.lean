/-
Strato 2, solo ENUNCIATI: le ipotesi analitiche e i bersagli, come proposizioni. Nessuna è dimostrata qui.
Lettura indipendente di Claude Fable 5.2, da confrontare con quella di Astra (18 dicembre 2026).
-/
module

public import Korselt.Base

@[expose] public section

set_option autoImplicit false

open scoped Classical

noncomputable section

namespace Korselt.Ipotesi

open Korselt

/-- GRH per le L di Dirichlet, nella forma `DirichletLZerosOnLine` dell'archivio di Alpöge:
ogni carattere (anche non primitivo), striscia aperta. -/
def GRH : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2

/-- La stima (D). La costante dipende solo da `σ`: è uniforme nel modulo, nel carattere e in `x`. -/
def HypD : Prop :=
  ∀ σ : ℝ, 1 / 2 < σ → σ < 1 → ∃ C : ℝ, 0 < C ∧
    ∀ (m : ℕ) [NeZero m] (χ : DirichletCharacter ℂ m), χ ≠ 1 → ∀ x : ℝ, 1 ≤ x →
      ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ (n : ZMod m) *
            ((Real.log (x / n) : ℝ) : ℂ)‖
        ≤ C * x ^ σ * Real.log (2 * m)

/-- `k` è liscio a livello `y`: ogni primo che divide `k` è al più `y`. -/
def Liscio (y : ℝ) (k : ℤ) : Prop := ∀ q : ℕ, q.Prime → (q : ℤ) ∣ k → (q : ℝ) ≤ y

/-- Lo zero non è liscio a nessun livello: la definizione non ammette il caso `p = a`. -/
theorem not_liscio_zero (y : ℝ) : ¬ Liscio y 0 := by
  intro h
  obtain ⟨q, hq1, hq2⟩ := Nat.exists_infinite_primes (⌈y⌉₊ + 1)
  have h1 := h q hq2 (dvd_zero _)
  have h2 : y ≤ ⌈y⌉₊ := Nat.le_ceil y
  have h3 : ((⌈y⌉₊ + 1 : ℕ) : ℝ) ≤ q := by exact_mod_cast hq1
  push_cast at h3
  linarith

/-- I primi `p ∈ (Y, 2Y]` con `p - a` liscio a livello `Y ^ θ`. -/
def serbatoio (a : ℤ) (θ Y : ℝ) : Set ℕ :=
  {p : ℕ | p.Prime ∧ Y < p ∧ (p : ℝ) ≤ 2 * Y ∧ Liscio (Y ^ θ) ((p : ℤ) - a)}

/-- Ingresso per una base fissata: proporzione positiva di primi con scarto liscio. -/
def Serbatoio (a : ℤ) (θ : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ Y₀ : ℝ, ∀ Y : ℝ, Y₀ ≤ Y →
    c * Y / Real.log Y ≤ ((serbatoio a θ Y).ncard : ℝ)

/-- Ingresso uniforme nel traslato, per il lemma del peso libero: stessa costante per ogni `1 ≤ a ≤ Y/2`. -/
def SerbatoioUniforme (θ : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ Y₀ : ℝ, ∀ Y : ℝ, Y₀ ≤ Y → ∀ a : ℕ, 1 ≤ a → (2 * a : ℝ) ≤ Y →
    c * Y / Real.log Y ≤ ((serbatoio (a : ℤ) θ Y).ncard : ℝ)

/-- Teorema 1 di Stadlmann (arXiv 2309.00425), trascritto. Ordine dei quantificatori:
per ogni `ε` esiste `δ`; per ogni `A` esiste `C`; poi per ogni `x > 1` e ogni intero `a`. -/
def Stadlmann : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, 1 < x → ∀ a : ℤ,
    ∑ q ∈ (Finset.Icc 1 ⌊x ^ ((1 : ℝ) / 2 + 1 / 40 - ε)⌋₊).filter fun q : ℕ =>
        Squarefree q ∧ (∀ p : ℕ, p.Prime → p ∣ q → (p : ℝ) < x ^ δ) ∧ IsCoprime (q : ℤ) a,
      |(({p : ℕ | p.Prime ∧ (p : ℝ) ≤ x ∧ (q : ℤ) ∣ (p : ℤ) - a}.ncard : ℝ)) -
        (({p : ℕ | p.Prime ∧ (p : ℝ) ≤ x ∧ Nat.Coprime p q}.ncard : ℝ)) / (Nat.totient q : ℝ)|
      ≤ C * x / Real.log x ^ A

/-- Bersaglio: per ogni `a ≠ 0` infiniti composti senza quadrati con insieme di Korselt esattamente `{a}`. -/
def BersaglioBaseUnica : Prop :=
  ∀ a : ℤ, a ≠ 0 → Set.Infinite {n : ℕ | Composto n ∧ ∀ c : ℤ, IsBase n c ↔ c = a}

/-- Bersaglio: infiniti numeri `(a, b)`-Carmichael. -/
def BersaglioAB (a b : ℤ) : Prop := Set.Infinite {n : ℕ | IsAB a b n}

/-- Bersaglio: infiniti numeri di Williams di qualche peso primo con `n`. -/
def BersaglioWilliams : Prop :=
  Set.Infinite {n : ℕ | ∃ α : ℕ, Nat.Coprime α n ∧ IsWilliams α n}

end Korselt.Ipotesi

#print axioms Korselt.Ipotesi.not_liscio_zero
#check @Korselt.Ipotesi.GRH
#check @Korselt.Ipotesi.HypD
#check @Korselt.Ipotesi.Stadlmann
#check @Korselt.Ipotesi.SerbatoioUniforme
#check @Korselt.Ipotesi.BersaglioBaseUnica
