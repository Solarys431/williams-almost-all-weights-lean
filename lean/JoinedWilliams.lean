module

public import InnerDensity

@[expose] public section
noncomputable section
namespace Korselt.Almost
open Finset Filter Real
open scoped Classical
set_option autoImplicit false

def level (θ : ℝ) (Y : ℕ) := (6 * (Y:ℝ))^θ
def rWeight (w n : ℕ) : ℝ :=
  let d := ∏ p ∈ (range w).filter Nat.Prime, p
  if Nat.Coprime n d then (d:ℝ) / Nat.totient d else 0

theorem joined_count {c τ η θ C : ℝ}
    (ht : 0 < τ) (ht1 : τ < 1) (hθ : θ < τ)
    (hc : 0 < c) (hu : UniformCube rWeight)
    (hm : SmoothMoments (level θ) c rWeight)
    (hp : PrunedSupply (level θ) c τ η θ C)
    (hη : 0 < η) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∃ (G : Finset ℕ) (Q : ℕ → ℕ) (V : ℕ → Finset ℕ),
      G ⊆ Icc 1 (scale τ X) ∧ (((Icc 1 (scale τ X) \ G).card : ℝ) ≤ ε * scale τ X) ∧
      (↑G : Set ℕ).PairwiseDisjoint V ∧
      ∀ a ∈ G, (X:ℝ)^(1-τ-η) ≤ (V a).card ∧ ((V a).card:ℝ) ≤ (X:ℝ)^(1-τ+η) ∧
        ∀ n ∈ V a, (X:ℝ)^(1-η) ≤ n ∧
          |(n.primeFactors.card:ℝ)-1-(scale τ X:ℝ)^τ| ≤ (1/log (scale τ X))*(scale τ X:ℝ)^τ ∧
          Capped (scale τ X) a (Q a) X (exactLow τ (scale τ X)) (exactHigh τ (scale τ X)) n :=
  exact_sandwich ht hη (toModel hc hu hm)
    (inner_of_pruned ht ht1.le hθ hp) ε hε

theorem joined_density {c τ η θ C : ℝ}
    (ht : 247/250 < τ) (hη : 0 < η) (hs : τ+η < 1) (hθ : θ < τ)
    (hc : 0 < c) (hu : UniformCube rWeight)
    (hm : SmoothMoments (level θ) c rWeight)
    (hp : PrunedSupply (level θ) c τ η θ C) :
    Tendsto (fun N : ℕ => ((Densita.good (247 / 250) N).card : ℝ) / N) atTop (nhds 1) :=
  Densita.inner_247 ht hη hs (toModel hc hu hm)
    (inner_of_pruned (by linarith) (by linarith) hθ hp)

#print axioms joined_count
#print axioms joined_density
#check @joined_count
#check @joined_density
end Korselt.Almost
