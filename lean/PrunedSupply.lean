module

public import ExactTransfer
public import AltezzaCertificato

@[expose] public section
noncomputable section
namespace Korselt.Almost
open Finset Filter Real Korselt.Selection
open scoped Classical
set_option autoImplicit false

structure Pruned (Y a q l u : ℕ) (target B : ℝ) where
  primes : Finset ℕ
  pool : Pool Y a q primes
  qlog : Real.log q ≤ B
  lower : 0 < l
  M : ℕ
  mod_eq : modulus q a = (M : ℤ)
  size : ℕ
  p : Fin size → ℕ
  inj : Function.Injective p
  mem : ∀ i, p i ∈ primes
  G : Type
  [group : AddCommGroup G]
  [fin : Fintype G]
  g : Fin size → G
  bit : G →+ ZMod 2
  unit : G →+ Additive (ZMod M)ˣ
  parity : ∀ i, bit (g i) = 1
  residue : ∀ i, ((Additive.toMul (unit (g i)) : (ZMod M)ˣ) : ZMod M) = p i
  prob : ℝ
  x : ℝ
  y : ℝ
  gap : ℝ
  hprob : prob ∈ Set.Icc (0:ℝ) 1
  hx : 0 < x
  hx1 : x ≤ 1
  hy : 1 ≤ y
  damp : ∀ ψ : AddChar G ℂ, ψ ≠ 0 → gap ≤ loss (fun _ => prob) g ψ
  budget : (Fintype.card G : ℝ) * Real.exp (-gap) + (Fintype.card G : ℝ) *
    (gen (fun _ : Fin size => prob) univ x / x ^ (l - 1) +
     gen (fun _ : Fin size => prob) univ y / y ^ (u + 1) + (⌊target⌋₊:ℝ) * prob ^ l) < 1



def Pruned.complete {Y a q X l u : ℕ} {target B : ℝ}
    (h : Pruned Y a q l u target B)
    (e : ∀ q : ℕ, log q ≤ B → q * (3*Y)^u ≤ X) :
    Spectral Y a q X l u target where
  height := e q h.qlog
  primes := h.primes
  pool := h.pool
  lower := h.lower
  M := h.M
  mod_eq := h.mod_eq
  size := h.size
  p := h.p
  inj := h.inj
  mem := h.mem
  G := h.G
  group := h.group
  fin := h.fin
  g := h.g
  bit := h.bit
  unit := h.unit
  parity := h.parity
  residue := h.residue
  prob := h.prob
  x := h.x
  y := h.y
  gap := h.gap
  hprob := h.hprob
  hx := h.hx
  hx1 := h.hx1
  hy := h.hy
  damp := h.damp
  budget := h.budget

def PrunedSupply (z : ℕ → ℝ) (c τ η θ C : ℝ) : Prop :=
  ∀ᶠ X : ℕ in atTop, ∃ Q : ℕ → ℕ, Set.InjOn Q (↑(Icc 1 (scale τ X)) : Set ℕ) ∧
    ∀ a ∈ Icc 1 (scale τ X), Eligible (scale τ X) a (z (scale τ X)) (c * scale τ X) →
      Nonempty (Pruned (scale τ X) a (Q a) (exactLow τ (scale τ X)) (exactHigh τ (scale τ X))
        ((X:ℝ)^(1-τ-η)) (C * (scale τ X : ℝ)^θ * log (scale τ X)))

theorem inner_of_pruned {z : ℕ → ℝ} {c τ η θ C : ℝ}
    (ht : 0 < τ) (ht1 : τ ≤ 1) (hθ : θ < τ)
    (s : PrunedSupply z c τ η θ C) : InnerSupply z c τ η := by
  filter_upwards [s,Altezza.altezza_crt (C:=C) ht ht1 hθ,
    (Omega22.scale_atTop ht).eventually_ge_atTop 1] with X h hh h1
  obtain ⟨Q,hQ,hP⟩ := h
  refine ⟨Q,hQ,?_⟩
  intro a ha he
  obtain ⟨p⟩ := hP a ha he
  refine ⟨p.complete ?_⟩
  intro q hq
  change 1 ≤ scale τ X at h1
  apply le_trans _ (hh q hq)
  exact Nat.mul_le_mul_left q (Nat.pow_le_pow_right (by omega) (Nat.floor_le_ceil _))

#print axioms inner_of_pruned
end Korselt.Almost
