module

public import OddCube
public import FibreCounting

@[expose] public section
noncomputable section
namespace Korselt.Almost
open Finset
open scoped Classical
set_option autoImplicit false

open Filter Real

theorem cube_density (grh : Ipotesi.GRH) {θ ρ : ℝ} (ht : 0 < θ) (hlt : θ < 1 / 2)
    (hr : 0 < ρ) (hr1 : ρ ≤ 1) (hu : UniformCube rWeight) (hf : SmoothOdd (level θ) ρ) :
    Tendsto (fun N : ℕ => ((Densita.good (247 / 250) N).card : ℝ) / N) atTop (nhds 1) :=
  density_from_fibres grh (by positivity) ht hlt (supply_one hr hr1 hu hf.cube)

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
          Capped (scale τ X) a (Q a) X (exactLow τ (scale τ X)) (exactHigh τ (scale τ X)) n :=
  count_from_fibres grh (by positivity) ht hlt hθ he hs (supply_one hr hr1 hu hf.cube) ε hε

#print axioms cube_density
#print axioms cube_count
#check @cube_density
#check @cube_count
end Korselt.Almost
