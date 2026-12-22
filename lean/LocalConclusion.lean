module

public import FourBounds
public import LocalMoments

@[expose] public section
noncomputable section
namespace Korselt.Almost
open Finset Filter Real
open scoped Classical
set_option autoImplicit false

theorem count_local {c τ η θ C : ℝ} {k : ℕ}
    (ht : 0 < τ) (ht1 : τ < 1) (hθ : θ < τ) (hs : τ+η < 1)
    (hc : 0 < c) (hu : UniformCube rWeight)
    (hm : LocalLimits (level θ) c)
    (pr : ClassLaw θ C) (cut : Pruning c τ η θ C k)
    (hη : 0 < η) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∃ (G : Finset ℕ) (Q : ℕ → ℕ) (V : ℕ → Finset ℕ),
      G ⊆ Icc 1 (scale τ X) ∧ (((Icc 1 (scale τ X) \ G).card : ℝ) ≤ ε * scale τ X) ∧
      (↑G : Set ℕ).PairwiseDisjoint V ∧
      ∀ a ∈ G, (X:ℝ)^(1-τ-η) ≤ (V a).card ∧ ((V a).card:ℝ) ≤ (X:ℝ)^(1-τ+η) ∧
        ∀ n ∈ V a, (X:ℝ)^(1-η) ≤ n ∧
          |(n.primeFactors.card:ℝ)-1-(scale τ X:ℝ)^τ| ≤ (1/log (scale τ X))*(scale τ X:ℝ)^τ ∧
          Capped (scale τ X) a (Q a) X (exactLow τ (scale τ X)) (exactHigh τ (scale τ X)) n :=
  exact_sandwich ht hη (toModel hc hu (moments_of_local hm))
    (inner_of_pruned ht ht1.le hθ (prune_of_mix ht hη hs (mix_of_options (options_of_estimates (by linarith) hc (progressions_of_law pr) cut)))) ε hε

theorem density_local {c τ η θ C : ℝ} {k : ℕ}
    (ht : 247/250 < τ) (hη : 0 < η) (hs : τ+η < 1) (hθ : θ < τ)
    (hc : 0 < c) (hu : UniformCube rWeight)
    (hm : LocalLimits (level θ) c)
    (pr : ClassLaw θ C) (cut : Pruning c τ η θ C k) :
    Tendsto (fun N : ℕ => ((Densita.good (247 / 250) N).card : ℝ) / N) atTop (nhds 1) :=
  Densita.inner_247 ht hη hs (toModel hc hu (moments_of_local hm))
    (inner_of_pruned (by linarith) (by linarith) hθ (prune_of_mix (by linarith) hη hs (mix_of_options (options_of_estimates (by linarith) hc (progressions_of_law pr) cut))))


#print axioms count_local
#print axioms density_local
#check @count_local
#check @density_local
end Korselt.Almost
