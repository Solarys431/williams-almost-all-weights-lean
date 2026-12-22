module

public import Mathlib

@[expose] public section

/- Negative control only: flip the sign in the product modulus. -/

set_option autoImplicit false
noncomputable section
namespace Korselt.Ipotesi

def GRH : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2

end Korselt.Ipotesi
end

set_option autoImplicit false
noncomputable section
namespace Korselt.Almost
open Finset
open scoped Classical
def supply (Y a : ℕ) (z : ℝ) :=
  ((Ioc (2*Y) (3*Y)).filter Nat.Prime).filter fun p =>
    ∀ q ∈ ((p-a)*(p+a)).primeFactors, (q:ℝ) ≤ z

def Eligible (Y a : ℕ) (z m : ℝ) : Prop :=
  m / ((2 : ℕ) : ℝ) ≤ ((supply Y a z).card:ℝ)*Real.log (3*Y:ℕ)
end Korselt.Almost
end

set_option autoImplicit false
noncomputable section
open Finset Filter
namespace Omega22
def primi (X : ℕ) : Finset ℕ := (range (X+1)).filter Nat.Prime
def molti (X k : ℕ) : Finset ℕ := (Ioc 0 X).filter fun n => k ≤ n.primeFactors.card
theorem conteggio_omega (X k : ℕ) :
    (k.factorial : ℝ) * (molti X k).card ≤ X * (∑ p ∈ primi X, (1 : ℝ) / (p : ℝ)) ^ k := by sorry

theorem esponente_omega (τ ε : ℝ) (hτ : 0 < τ) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ k : ℕ, τ * Real.log X / Real.log (Real.log X) ≤ k →
      ((molti X k).card : ℝ) ≤ (X : ℝ) ^ (1 - τ + ε) := by sorry

end Omega22
namespace Korselt
def Cond (a b : ℤ) (n : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ n → (p:ℤ) - a ∣ (n:ℤ) - b
def Composto (n : ℕ) : Prop := Squarefree n ∧ 1 < n ∧ ¬ n.Prime
def IsBase (n : ℕ) (a : ℤ) : Prop := a ≠ 0 ∧ (n:ℤ) ≠ a ∧ Cond a a n
def IsWilliams (α n : ℕ) : Prop :=
  0 < α ∧ Composto n ∧ IsBase n (α:ℤ) ∧ IsBase n (-(α:ℤ))
end Korselt

namespace Korselt.Almost
open Real
open scoped Classical

section
variable {G : Type} [Fintype G] [AddCommGroup G]
def av (f : G → ℝ) : ℝ := (∑ x, f x) / Fintype.card G

def delta (f : G → ℝ) (t x : G) := f x * f (x+t)

def cubeMean (F : G → ℝ) :=
  av (fun t => av (fun u => av (fun v =>
    av (fun m => delta (delta (delta F t) u) v m))))

end

def modulus (p a : ℕ) : ℤ := ((p : ℤ) - a) * ((p : ℤ) - a)

def Strong (a n : ℕ) : Prop :=
  IsWilliams a n ∧ a.Coprime n ∧ Odd n.primeFactors.card ∧
  ∀ p ∈ n.primeFactors, a < p ∧ modulus p a ∣ (n : ℤ) - p

def Capped (Y a q X l u n : ℕ) : Prop :=
  Strong a n ∧ n ≤ X ∧ l + 1 ≤ n.primeFactors.card ∧
  n.primeFactors.card ≤ u + 1 ∧ q ∈ n.primeFactors ∧ 3*Y < q ∧
  ∀ p ∈ n.primeFactors, p = q ∨ (2 * Y < p ∧ p ≤ 3 * Y)

def scale (τ : ℝ) (X : ℕ) :=
  ⌊(τ * log X / log (log X)) ^ (1/τ)⌋₊

def low (τ : ℝ) (Y : ℕ) := ⌊(1 - 1 / log Y) * (Y:ℝ)^τ⌋₊
def high (τ : ℝ) (Y : ℕ) := ⌈(1 + 1 / log Y) * (Y:ℝ)^τ⌉₊

theorem sharp_upper (τ ε : ℝ) (hτ : 0 < τ) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ((Omega22.molti X (low τ (scale τ X))).card : ℝ) ≤
      (X:ℝ)^(1-τ+ε) := by sorry

def exactLow (τ : ℝ) (Y : ℕ) := ⌈(1-1/log Y) * (Y:ℝ)^τ⌉₊

def exactHigh (τ : ℝ) (Y : ℕ) := ⌊(1+1/log Y) * (Y:ℝ)^τ⌋₊

namespace Densita

def Good (η : ℝ) (a : ℕ) : Prop :=
  ∃ V : Finset ℕ, ((2 : ℕ) : ℝ) ^ ⌊(a : ℝ) ^ η⌋₊ < V.card ∧
    ∀ n ∈ V, Strong a n ∧ (a : ℝ) ^ η ≤ n.primeFactors.card

def good (η : ℝ) (N : ℕ) : Finset ℕ := (Icc 1 N).filter (fun a => Good η a)

end Densita

def level (θ : ℝ) (Y : ℕ) := (6 * (Y:ℝ))^θ

def rWeight (w n : ℕ) : ℝ :=
  let d := ∏ p ∈ (range w).filter Nat.Prime, p
  if Nat.Coprime n d then (d:ℝ) / Nat.totient d else 0

def AlmostSupply (z : ℕ → ℝ) (c : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ Y : ℕ in atTop, (((Icc 1 Y).filter fun a =>
      ¬ Eligible Y a (z Y) (c*Y)).card : ℝ) ≤ ε * Y

def Rich (Y a : ℕ) (z α : ℝ) : Prop := (Y:ℝ)^α ≤ (supply Y a z).card

def SparseFibre (z : ℕ → ℝ) (α : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ Y : ℕ in atTop, (((Icc 1 Y).filter fun a =>
      ¬ Rich Y a (z Y) α).card : ℝ) ≤ ε * Y

def NearFull (θ : ℝ) : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 → SparseFibre (level θ) α

def smoothFlag (z : ℝ) (t : ℕ) : ℝ :=
  if ∀ p ∈ t.primeFactors, (p:ℝ) ≤ z then 1 else 0

def onBand (Y q : ℕ) (w : ℕ → ℝ) (r : ZMod q) :=
  if r.val ∈ Ioc (2*Y) (3*Y) then w r.val else 0

def centered (Y q : ℕ) (z ρ : ℝ) (x : ZMod q) : ℝ :=
  if x.val ∈ Ioc Y (4*Y) then smoothFlag z x.val - ρ else 0

open ArithmeticFunction hiding log id

def diffWeight (w : ℕ → ℝ) (n : ℕ) := vonMangoldt n - w n

def UniformCube (w : ℕ → ℕ → ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → ∃ W : ℕ, ∀ᶠ Y : ℕ in atTop,
    ∃ q : ℕ, 4*Y < q ∧ q ≤ 24*Y ∧
      ∃ _ : NeZero q, cubeMean (onBand Y q (diffWeight (w W))) ≤ t^8

def SmoothOdd (z : ℕ → ℝ) (ρ : ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → ∀ᶠ Y : ℕ in atTop,
    ∃ q : ℕ, 12*Y < q ∧ q ≤ 24*Y ∧ Odd q ∧
      ∃ _ : NeZero q, cubeMean (centered Y q (z Y) ρ) ≤ t^8

theorem count_near (grh : Ipotesi.GRH) {θ τ η : ℝ}
    (ht : 0 < θ) (hlt : θ < 1 / 2) (hθ : θ < τ)
    (he : 0 < η) (hs : τ+η < 1) (H : NearFull θ)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∃ (G : Finset ℕ) (Q : ℕ → ℕ) (V : ℕ → Finset ℕ),
      G ⊆ Icc 1 (scale τ X) ∧ (((Icc 1 (scale τ X) \ G).card : ℝ) ≤ ε * scale τ X) ∧
      (↑G : Set ℕ).PairwiseDisjoint V ∧
      ∀ a ∈ G, (X:ℝ)^(1-τ-η) ≤ (V a).card ∧ ((V a).card:ℝ) ≤ (X:ℝ)^(1-τ+η) ∧
        ∀ n ∈ V a, (X:ℝ)^(1-η) ≤ n ∧
          |(n.primeFactors.card:ℝ)-1-(scale τ X:ℝ)^τ| ≤ (1/log (scale τ X))*(scale τ X:ℝ)^τ ∧
          Capped (scale τ X) a (Q a) X (exactLow τ (scale τ X)) (exactHigh τ (scale τ X)) n := by sorry

theorem density_999 (grh : Ipotesi.GRH)
    (h : SparseFibre (level (12/25)) (999/1000)) :
    Tendsto (fun N : ℕ => ((Densita.good (247 / 250) N).card : ℝ) / N) atTop (nhds 1) := by sorry

theorem count_from_fibres (grh : Ipotesi.GRH) {θ c τ η : ℝ} (hc : 0 < c)
    (ht : 0 < θ) (hlt : θ < 1 / 2) (hθ : θ < τ)
    (he : 0 < η) (hs : τ+η < 1) (H : AlmostSupply (level θ) c)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∃ (G : Finset ℕ) (Q : ℕ → ℕ) (V : ℕ → Finset ℕ),
      G ⊆ Icc 1 (scale τ X) ∧ (((Icc 1 (scale τ X) \ G).card : ℝ) ≤ ε * scale τ X) ∧
      (↑G : Set ℕ).PairwiseDisjoint V ∧
      ∀ a ∈ G, (X:ℝ)^(1-τ-η) ≤ (V a).card ∧ ((V a).card:ℝ) ≤ (X:ℝ)^(1-τ+η) ∧
        ∀ n ∈ V a, (X:ℝ)^(1-η) ≤ n ∧
          |(n.primeFactors.card:ℝ)-1-(scale τ X:ℝ)^τ| ≤ (1/log (scale τ X))*(scale τ X:ℝ)^τ ∧
          Capped (scale τ X) a (Q a) X (exactLow τ (scale τ X)) (exactHigh τ (scale τ X)) n := by sorry

theorem density_from_fibres (grh : Ipotesi.GRH) {θ c : ℝ} (hc : 0 < c)
    (ht : 0 < θ) (hlt : θ < 1 / 2) (H : AlmostSupply (level θ) c) :
    Tendsto (fun N : ℕ => ((Densita.good (247 / 250) N).card : ℝ) / N) atTop (nhds 1) := by sorry

theorem cube_density (grh : Ipotesi.GRH) {θ ρ : ℝ} (ht : 0 < θ) (hlt : θ < 1 / 2)
    (hr : 0 < ρ) (hr1 : ρ ≤ 1) (hu : UniformCube rWeight) (hf : SmoothOdd (level θ) ρ) :
    Tendsto (fun N : ℕ => ((Densita.good (247 / 250) N).card : ℝ) / N) atTop (nhds 1) := by sorry

theorem cube_count (grh : Ipotesi.GRH) {θ ρ τ η : ℝ}
    (ht : 0 < θ) (hlt : θ < 1 / 2) (hθ : θ < τ)
    (he : 0 < η) (hs : τ+η < 1) (hr : 0 < ρ) (hr1 : ρ ≤ 1)
    (hu : UniformCube rWeight) (hf : SmoothOdd (level θ) ρ)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∃ (G : Finset ℕ) (Q : ℕ → ℕ) (V : ℕ → Finset ℕ),
      G ⊆ Icc 1 (scale τ X) ∧ (((Icc 1 (scale τ X) \ G).card : ℝ) ≤ ε * scale τ X) ∧
      (↑G : Set ℕ).PairwiseDisjoint V ∧
      ∀ a ∈ G, (X:ℝ)^(1-τ-η) ≤ (V a).card ∧ ((V a).card:ℝ) ≤ (X:ℝ)^(1-τ+η) ∧
        ∀ n ∈ V a, (X:ℝ)^(1-η) ≤ n ∧
          |(n.primeFactors.card:ℝ)-1-(scale τ X:ℝ)^τ| ≤ (1/log (scale τ X))*(scale τ X:ℝ)^τ ∧
          Capped (scale τ X) a (Q a) X (exactLow τ (scale τ X)) (exactHigh τ (scale τ X)) n := by sorry

namespace Window
abbrev Quad (α : Type) := α × α × α × α
abbrev V := Bool × Bool × Bool

def corners {α : Type} (x a b c d e f g : α) : V → α
  | (false,false,false) => x
  | (true,false,false) => a
  | (false,true,false) => b
  | (true,true,false) => d
  | (false,false,true) => c
  | (true,false,true) => e
  | (false,true,true) => f
  | (true,true,true) => g

def points {G : Type} [AddCommGroup G] (p : Quad G) : V → G :=
  let (t,u,v,x) := p
  corners x (x+t) (x+u) (x+v) (x+u+t) (x+v+t) (x+v+u) (x+v+u+t)

def inside (l n : ℕ) (p : Quad ℤ) := ∀ j, (l:ℤ) < points p j ∧ points p j ≤ n

def window (l n : ℕ) : Finset (Quad ℤ) :=
  let B := Icc (-(n:ℤ)) (n:ℤ)
  (B ×ˢ B ×ˢ B ×ˢ B).filter (inside l n)

def raw (l n : ℕ) (f : ℕ → ℝ) :=
  ∑ p ∈ window l n, ∏ i, f (points p i).toNat

def mixed (l n : ℕ) (f : ℕ → ℝ) (s : Finset V) :=
  ∑ p ∈ window l n, ∏ i ∈ s, f (points p i).toNat

def InitialU3 (w : ℕ → ℕ → ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → ∃ W : ℕ, ∀ᶠ n : ℕ in atTop,
    raw 0 n (diffWeight (w W)) ≤ t^8 * (window 0 n).card

def FriableForms (z : ℕ → ℝ) (r : ℝ) : Prop :=
  ∀ s : Finset V, s.Nonempty → ∀ e : ℝ, 0 < e → ∀ᶠ Y : ℕ in atTop,
    |mixed Y (4*Y) (smoothFlag (z Y)) s - (window Y (4*Y)).card * r^s.card| ≤ e*(Y:ℝ)^4

theorem integer_supply {z : ℕ → ℝ} {ρ : ℝ} (hr : 0 < ρ) (hr1 : ρ ≤ 1)
    (hu : InitialU3 rWeight) (hf : FriableForms z ρ) :
    AlmostSupply z (ρ^2/2) := by sorry

theorem integer_density (grh : Ipotesi.GRH) {θ ρ : ℝ} (ht : 0 < θ) (hlt : θ < 1 / 2)
    (hr : 0 < ρ) (hr1 : ρ ≤ 1) (hu : InitialU3 rWeight) (hf : FriableForms (level θ) ρ) :
    Tendsto (fun N : ℕ => ((Densita.good (247 / 250) N).card : ℝ) / N) atTop (nhds 1) := by sorry

theorem integer_count (grh : Ipotesi.GRH) {θ ρ τ η : ℝ}
    (ht : 0 < θ) (hlt : θ < 1 / 2) (hθ : θ < τ)
    (he : 0 < η) (hs : τ+η < 1) (hr : 0 < ρ) (hr1 : ρ ≤ 1)
    (hu : InitialU3 rWeight) (hf : FriableForms (level θ) ρ)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∃ (G : Finset ℕ) (Q : ℕ → ℕ) (V : ℕ → Finset ℕ),
      G ⊆ Icc 1 (scale τ X) ∧ (((Icc 1 (scale τ X) \ G).card : ℝ) ≤ ε * scale τ X) ∧
      (↑G : Set ℕ).PairwiseDisjoint V ∧
      ∀ a ∈ G, (X:ℝ)^(1-τ-η) ≤ (V a).card ∧ ((V a).card:ℝ) ≤ (X:ℝ)^(1-τ+η) ∧
        ∀ n ∈ V a, (X:ℝ)^(1-η) ≤ n ∧
          |(n.primeFactors.card:ℝ)-1-(scale τ X:ℝ)^τ| ≤ (1/log (scale τ X))*(scale τ X:ℝ)^τ ∧
          Capped (scale τ X) a (Q a) X (exactLow τ (scale τ X)) (exactHigh τ (scale τ X)) n := by sorry
end Window
end Korselt.Almost
end
