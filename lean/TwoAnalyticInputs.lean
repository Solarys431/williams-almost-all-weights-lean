module

public import BoundedMix

@[expose] public section
noncomputable section
namespace Korselt.Almost
open Finset Filter Real
open scoped Classical
set_option autoImplicit false

theorem pruning_grh (grh : Ipotesi.GRH) {c θ τ η : ℝ} (hc : 0 < c)
    (ht : 0 < θ) (ht' : θ < 1/2) (hθ : θ < τ)
    (he : 0 < η) (hs : τ+η < 1) :
    ∃ k : ℕ, Pruning c τ η θ (classConst θ) k := by
  let δ := (τ-θ)/8
  let β := 1 - min δ (min (η/8) (1/2-θ))/2
  have hd : 0 < δ := by unfold δ; linarith
  obtain ⟨hl,hu,hv,hw⟩ :
      1/2+θ < β ∧ β < 1 ∧ 1 < β+δ ∧ 1-β < η/8 := by
    have hh := lt_min hd (lt_min (by positivity : 0 < η/8) (by linarith : 0 < 1/2-θ))
    have h1 := min_le_left δ (min (η/8) (1/2-θ))
    have h2 := min_le_right δ (min (η/8) (1/2-θ))
    have h3 := min_le_left (η/8) (1/2-θ)
    have h4 := min_le_right (η/8) (1/2-θ)
    unfold β
    constructor
    · linarith
    exact ⟨by linarith,by linarith,by linarith⟩
  have hτ : 0 < τ := ht.trans hθ
  exact prune_exists hτ hc (by linarith : θ ≤ β) hu
    (units_of_rows grh ht hτ hl hu (bounded_mix_proved hτ (by linarith) he hs hd
      (by unfold δ; linarith) hv hw))

#print axioms pruning_grh
#check @pruning_grh
theorem count_analytic {c τ η θ : ℝ}
    (ht : 0 < τ) (ht1 : τ < 1) (hθ : θ < τ) (hs : τ+η < 1)
    (hc : 0 < c) (hu : UniformCube rWeight)
    (hm : LocalLimits (level θ) c)
    (grh : Ipotesi.GRH) (htheta : 0 < θ) (hlt : θ < 1/2)
    (hη : 0 < η) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∃ (G : Finset ℕ) (Q : ℕ → ℕ) (V : ℕ → Finset ℕ),
      G ⊆ Icc 1 (scale τ X) ∧ (((Icc 1 (scale τ X) \ G).card : ℝ) ≤ ε * scale τ X) ∧
      (↑G : Set ℕ).PairwiseDisjoint V ∧
      ∀ a ∈ G, (X:ℝ)^(1-τ-η) ≤ (V a).card ∧ ((V a).card:ℝ) ≤ (X:ℝ)^(1-τ+η) ∧
        ∀ n ∈ V a, (X:ℝ)^(1-η) ≤ n ∧
          |(n.primeFactors.card:ℝ)-1-(scale τ X:ℝ)^τ| ≤ (1/log (scale τ X))*(scale τ X:ℝ)^τ ∧
          Capped (scale τ X) a (Q a) X (exactLow τ (scale τ X)) (exactHigh τ (scale τ X)) n :=
  exact_sandwich ht hη (toModel hc hu (moments_of_local hm))
    (inner_of_pruned ht ht1.le hθ (prune_of_mix ht hη hs (mix_of_options (options_of_estimates (by linarith) hc (progressions_grh grh htheta)
        (pruning_grh grh hc htheta hlt hθ hη hs).choose_spec)))) ε hε

theorem density_analytic {c τ η θ : ℝ}
    (ht : 247/250 < τ) (hη : 0 < η) (hs : τ+η < 1) (hθ : θ < τ)
    (hc : 0 < c) (hu : UniformCube rWeight)
    (hm : LocalLimits (level θ) c)
    (grh : Ipotesi.GRH) (htheta : 0 < θ) (hlt : θ < 1/2) :
    Tendsto (fun N : ℕ => ((Densita.good (247 / 250) N).card : ℝ) / N) atTop (nhds 1) :=
  Densita.inner_247 ht hη hs (toModel hc hu (moments_of_local hm))
    (inner_of_pruned (by linarith) (by linarith) hθ (prune_of_mix (by linarith) hη hs (mix_of_options (options_of_estimates (by linarith) hc (progressions_grh grh htheta)
        (pruning_grh grh hc htheta hlt hθ hη hs).choose_spec))))


#print axioms count_analytic
#print axioms density_analytic
#check @count_analytic
#check @density_analytic
end Korselt.Almost
