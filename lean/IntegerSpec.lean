module

public import Mathlib

@[expose] public section

/-!
# Counting Williams numbers for almost all weights (preprint 0.11)

Independent statement file for twelve comparisons. Read `integer_count`, `integer_density`
and `sharp_upper` for the main claims. The lower estimates have explicit analytic premises.
The holes here specify targets only. The proof module `IntegerResult` does not import this file.
-/

set_option autoImplicit false
noncomputable section
namespace Korselt.Ipotesi
/-- Dirichlet GRH: all zeros of every Dirichlet L-function in the open critical strip have real part 1/2. -/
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
/-- Primes in (2Y,3Y] whose two shifts have no prime factor above z. Used only for a ≤ Y, so p > a. -/
def supply (Y a : ℕ) (z : ℝ) :=
  ((Ioc (2*Y) (3*Y)).filter Nat.Prime).filter fun p =>
    ∀ q ∈ ((p-a)*(p+a)).primeFactors, (q:ℝ) ≤ z
/-- Supply of size at least m / (2 log(3Y)), expressed without division. -/
def Eligible (Y a : ℕ) (z m : ℝ) : Prop :=
  m / ((2 : ℕ) : ℝ) ≤ ((supply Y a z).card:ℝ)*Real.log (3*Y:ℕ)
end Korselt.Almost
end

set_option autoImplicit false
noncomputable section
open Finset Filter
namespace Omega22
/-- Primes at most X. -/
def primi (X : ℕ) : Finset ℕ := (range (X+1)).filter Nat.Prime
/-- Positive integers at most X with at least k distinct prime factors. -/
def molti (X k : ℕ) : Finset ℕ := (Ioc 0 X).filter fun n => k ≤ n.primeFactors.card
/-- Unconditional factorial-moment upper bound for the size of molti. -/
theorem conteggio_omega (X k : ℕ) :
    (k.factorial : ℝ) * (molti X k).card ≤ X * (∑ p ∈ primi X, (1 : ℝ) / (p : ℝ)) ^ k := by sorry

/-- Unconditional asymptotic upper bound, uniform in every k at or above the indicated threshold. -/
theorem esponente_omega (τ ε : ℝ) (hτ : 0 < τ) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ k : ℕ, τ * Real.log X / Real.log (Real.log X) ≤ k →
      ((molti X k).card : ℝ) ≤ (X : ℝ) ^ (1 - τ + ε) := by sorry

end Omega22
namespace Korselt
/-- For every prime p dividing n, p − a divides n − b in the integers. -/
def Cond (a b : ℤ) (n : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ n → (p:ℤ) - a ∣ (n:ℤ) - b
/-- Squarefree composite integer greater than one. -/
def Composto (n : ℕ) : Prop := Squarefree n ∧ 1 < n ∧ ¬ n.Prime
/-- A nonzero integer a different from n satisfying the one-sided Korselt condition. -/
def IsBase (n : ℕ) (a : ℤ) : Prop := a ≠ 0 ∧ (n:ℤ) ≠ a ∧ Cond a a n
/-- A positive weight and a squarefree composite with both signed Korselt bases. -/
def IsWilliams (α n : ℕ) : Prop :=
  0 < α ∧ Composto n ∧ IsBase n (α:ℤ) ∧ IsBase n (-(α:ℤ))
end Korselt

namespace Korselt.Almost
open Real
open scoped Classical

section
variable {G : Type} [Fintype G] [AddCommGroup G]
/-- Normalized sum on a finite additive group. -/
def av (f : G → ℝ) : ℝ := (∑ x, f x) / Fintype.card G
/-- Real multiplicative difference, without conjugation because the functions are real. -/
def delta (f : G → ℝ) (t x : G) := f x * f (x+t)
/-- Mean of the eight vertex products over a uniform base point and three independent steps. -/
def cubeMean (F : G → ℝ) :=
  av (fun t => av (fun u => av (fun v =>
    av (fun m => delta (delta (delta F t) u) v m))))

end
/-- Product of the two integer shifts, not their least common multiple. -/
def modulus (p a : ℕ) : ℤ := ((p : ℤ) - a) * ((p : ℤ) + a)
/-- Coprime Williams pair with odd prime-factor count, p > a and p² − a² dividing n − p at every factor. -/
def Strong (a n : ℕ) : Prop :=
  IsWilliams a n ∧ a.Coprime n ∧ Odd n.primeFactors.card ∧
  ∀ p ∈ n.primeFactors, a < p ∧ modulus p a ∣ (n : ℤ) - p
/-- Strong witness up to X with q above 3Y and between l and u other prime factors, all in (2Y,3Y]. -/
def Capped (Y a q X l u n : ℕ) : Prop :=
  Strong a n ∧ n ≤ X ∧ l + 1 ≤ n.primeFactors.card ∧
  n.primeFactors.card ≤ u + 1 ∧ q ∈ n.primeFactors ∧ 3*Y < q ∧
  ∀ p ∈ n.primeFactors, p = q ∨ (2 * Y < p ∧ p ≤ 3 * Y)
/-- Rounded upper limit for the weights as a function of τ and X. -/
def scale (τ : ℝ) (X : ℕ) :=
  ⌊(τ * log X / log (log X)) ^ (1/τ)⌋₊
/-- Outward-rounded lower cutoff on the number of small prime factors. -/
def low (τ : ℝ) (Y : ℕ) := ⌊(1 - 1 / log Y) * (Y:ℝ)^τ⌋₊
/-- Outward-rounded upper cutoff on the number of small prime factors. -/
def high (τ : ℝ) (Y : ℕ) := ⌈(1 + 1 / log Y) * (Y:ℝ)^τ⌉₊

/-- Theorem 1, converse: an unconditional bound even without the divisibility conditions. -/
theorem sharp_upper (τ ε : ℝ) (hτ : 0 < τ) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ((Omega22.molti X (low τ (scale τ X))).card : ℝ) ≤
      (X:ℝ)^(1-τ+ε) := by sorry
/-- Least integer in the small-factor window, when nonempty. -/
def exactLow (τ : ℝ) (Y : ℕ) := ⌈(1-1/log Y) * (Y:ℝ)^τ⌉₊
/-- Greatest integer in the small-factor window, when nonempty. -/
def exactHigh (τ : ℝ) (Y : ℕ) := ⌊(1+1/log Y) * (Y:ℝ)^τ⌋₊

namespace Densita
/-- More than 2 to the floor of a^η distinct strong witnesses, each with at least a^η prime factors. -/
def Good (η : ℝ) (a : ℕ) : Prop :=
  ∃ V : Finset ℕ, ((2 : ℕ) : ℝ) ^ ⌊(a : ℝ) ^ η⌋₊ < V.card ∧
    ∀ n ∈ V, Strong a n ∧ (a : ℝ) ^ η ≤ n.primeFactors.card
/-- Good weights in the interval from 1 through N. -/
def good (η : ℝ) (N : ℕ) : Finset ℕ := (Icc 1 N).filter (fun a => Good η a)

end Densita
/-- Smoothness cutoff (6Y)^θ in the paper. -/
def level (θ : ℝ) (Y : ℕ) := (6 * (Y:ℝ))^θ
/-- Periodic prime model: product d of primes below w, with mass d/φ(d) on units and zero elsewhere. -/
def rWeight (w n : ℕ) : ℝ :=
  let d := ∏ p ∈ (range w).filter Nat.Prime, p
  if Nat.Coprime n d then (d:ℝ) / Nat.totient d else 0
/-- At almost all weights up to Y the supply passes the threshold with m = cY. -/
def AlmostSupply (z : ℕ → ℝ) (c : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ Y : ℕ in atTop, (((Icc 1 Y).filter fun a =>
      ¬ Eligible Y a (z Y) (c*Y)).card : ℝ) ≤ ε * Y
/-- At least Y^α primes in the supply. -/
def Rich (Y a : ℕ) (z α : ℝ) : Prop := (Y:ℝ)^α ≤ (supply Y a z).card
/-- The proportion of weights failing Rich tends to zero. -/
def SparseFibre (z : ℕ → ℝ) (α : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ Y : ℕ in atTop, (((Icc 1 Y).filter fun a =>
      ¬ Rich Y a (z Y) α).card : ℝ) ≤ ε * Y
/-- SparseFibre at every fixed exponent strictly between zero and one. -/
def NearFull (θ : ℝ) : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 → SparseFibre (level θ) α
/-- Indicator that every prime divisor is at most z; only positive arguments are needed. -/
def smoothFlag (z : ℝ) (t : ℕ) : ℝ :=
  if ∀ p ∈ t.primeFactors, (p:ℝ) ≤ z then 1 else 0
/-- Weight on canonical representatives in (2Y,3Y], extended by zero. -/
def onBand (Y q : ℕ) (w : ℕ → ℝ) (r : ZMod q) :=
  if r.val ∈ Ioc (2*Y) (3*Y) then w r.val else 0
/-- Smoothness indicator minus ρ on (Y,4Y], extended by zero. -/
def centered (Y q : ℕ) (z ρ : ℝ) (x : ZMod q) : ℝ :=
  if x.val ∈ Ioc Y (4*Y) then smoothFlag z x.val - ρ else 0

open ArithmeticFunction hiding log id
/-- Von Mangoldt minus the comparison weight. -/
def diffWeight (w : ℕ → ℝ) (n : ℕ) := vonMangoldt n - w n
/-- Band cube estimate with W chosen before Y; an assumption, not a prime theorem proved here. -/
def UniformCube (w : ℕ → ℕ → ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → ∃ W : ℕ, ∀ᶠ Y : ℕ in atTop,
    ∃ q : ℕ, 4*Y < q ∧ q ≤ 24*Y ∧
      ∃ _ : NeZero q, cubeMean (onBand Y q (diffWeight (w W))) ≤ t^8
/-- Centered smoothness estimate on a suitable odd cyclic group; a separate assumption. -/
def SmoothOdd (z : ℕ → ℝ) (ρ : ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → ∀ᶠ Y : ℕ in atTop,
    ∃ q : ℕ, 12*Y < q ∧ q ≤ 24*Y ∧ Odd q ∧
      ∃ _ : NeZero q, cubeMean (centered Y q (z Y) ρ) ≤ t^8

/-- Counting implication from Dirichlet GRH and near-full fibres. -/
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

/-- Density one from Dirichlet GRH and the indicated single sparse-fibre exponent. -/
theorem density_999 (grh : Ipotesi.GRH)
    (h : SparseFibre (level (12/25)) (999/1000)) :
    Tendsto (fun N : ℕ => ((Densita.good (247 / 250) N).card : ℝ) / N) atTop (nhds 1) := by sorry

/-- Counting implication from Dirichlet GRH and a positive supply constant. -/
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

/-- Density-one implication from Dirichlet GRH and a positive supply constant. -/
theorem density_from_fibres (grh : Ipotesi.GRH) {θ c : ℝ} (hc : 0 < c)
    (ht : 0 < θ) (hlt : θ < 1 / 2) (H : AlmostSupply (level θ) c) :
    Tendsto (fun N : ℕ => ((Densita.good (247 / 250) N).card : ℝ) / N) atTop (nhds 1) := by sorry

/-- Density-one implication from Dirichlet GRH and two cyclic cube estimates. -/
theorem cube_density (grh : Ipotesi.GRH) {θ ρ : ℝ} (ht : 0 < θ) (hlt : θ < 1 / 2)
    (hr : 0 < ρ) (hr1 : ρ ≤ 1) (hu : UniformCube rWeight) (hf : SmoothOdd (level θ) ρ) :
    Tendsto (fun N : ℕ => ((Densita.good (247 / 250) N).card : ℝ) / N) atTop (nhds 1) := by sorry

/-- Counting implication from Dirichlet GRH and two cyclic cube estimates. -/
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
/-- Three additive steps and one base point. -/
abbrev Quad (α : Type) := α × α × α × α
/-- Labels of the eight vertices of a three-dimensional cube. -/
abbrev V := Bool × Bool × Bool
/-- Index the eight supplied values by Boolean triples. -/
def corners {α : Type} (x a b c d e f g : α) : V → α
  | (false,false,false) => x
  | (true,false,false) => a
  | (false,true,false) => b
  | (true,true,false) => d
  | (false,false,true) => c
  | (true,false,true) => e
  | (false,true,true) => f
  | (true,true,true) => g
/-- The points of the additive cube, indexed by V. -/
def points {G : Type} [AddCommGroup G] (p : Quad G) : V → G :=
  let (t,u,v,x) := p
  corners x (x+t) (x+u) (x+v) (x+u+t) (x+v+t) (x+v+u) (x+v+u+t)
/-- Every vertex lies in the half-open integer interval (l,n]. -/
def inside (l n : ℕ) (p : Quad ℤ) := ∀ j, (l:ℤ) < points p j ∧ points p j ≤ n
/-- Integer cubes inside (l,n], enumerated by steps and base in the box from −n to n. -/
def window (l n : ℕ) : Finset (Quad ℤ) :=
  let B := Icc (-(n:ℤ)) (n:ℤ)
  (B ×ˢ B ×ˢ B ×ˢ B).filter (inside l n)
/-- Unnormalized sum over the integer window of the eightfold products. -/
def raw (l n : ℕ) (f : ℕ → ℝ) :=
  ∑ p ∈ window l n, ∏ i, f (points p i).toNat
/-- The corresponding products restricted to the subset s of vertex labels. -/
def mixed (l n : ℕ) (f : ℕ → ℝ) (s : Finset V) :=
  ∑ p ∈ window l n, ∏ i ∈ s, f (points p i).toNat
/-- Normalized initial-interval cube bound for von Mangoldt minus a fixed periodic weight; assumed. -/
def InitialU3 (w : ℕ → ℕ → ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → ∃ W : ℕ, ∀ᶠ n : ℕ in atTop,
    raw 0 n (diffWeight (w W)) ≤ t^8 * (window 0 n).card
/-- For every nonempty vertex subset the joint smooth count has the stated main term and o(Y⁴) error; assumed. -/
def FriableForms (z : ℕ → ℝ) (r : ℝ) : Prop :=
  ∀ s : Finset V, s.Nonempty → ∀ e : ℝ, 0 < e → ∀ᶠ Y : ℕ in atTop,
    |mixed Y (4*Y) (smoothFlag (z Y)) s - (window Y (4*Y)).card * r^s.card| ≤ e*(Y:ℝ)^4

/-- Section 2 reduction from the two integer estimates. No Dirichlet GRH is used in this implication. -/
theorem integer_supply {z : ℕ → ℝ} {ρ : ℝ} (hr : 0 < ρ) (hr1 : ρ ≤ 1)
    (hu : InitialU3 rWeight) (hf : FriableForms z ρ) :
    AlmostSupply z (ρ^2/2) := by sorry

/-- Corollary 2: density one subject to Dirichlet GRH and both integer estimates, not for any prescribed weight. -/
theorem integer_density (grh : Ipotesi.GRH) {θ ρ : ℝ} (ht : 0 < θ) (hlt : θ < 1 / 2)
    (hr : 0 < ρ) (hr1 : ρ ≤ 1) (hu : InitialU3 rWeight) (hf : FriableForms (level θ) ρ) :
    Tendsto (fun N : ℕ => ((Densita.good (247 / 250) N).card : ℝ) / N) atTop (nhds 1) := by sorry

/-- Theorem 1, conditional reduction: disjoint families at a common height with the exact factor window. -/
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
