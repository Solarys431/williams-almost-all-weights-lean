module

public import JoinedWilliams
public import MixingData

@[expose] public section
noncomputable section
namespace Korselt.Almost
open Finset Filter Real
open scoped Classical
set_option autoImplicit false

def MixingSupply (z : ℕ → ℝ) (c τ η θ C : ℝ) : Prop :=
  ∀ᶠ X : ℕ in atTop, ∃ Q : ℕ → ℕ, Set.InjOn Q (↑(Icc 1 (scale τ X)) : Set ℕ) ∧
    ∀ a ∈ Icc 1 (scale τ X), Eligible (scale τ X) a (z (scale τ X)) (c * scale τ X) →
      Nonempty (Mixing (scale τ X) a (Q a) X τ η
        (C * (scale τ X : ℝ)^θ * log (scale τ X)))

theorem prune_of_mix {z : ℕ → ℝ} {c τ η θ C : ℝ} (ht : 0 < τ) (he : 0 < η) (hs : τ+η < 1)
    (H : MixingSupply z c τ η θ C) : PrunedSupply z c τ η θ C := by
  have t : Tendsto (fun X => log (scale τ X)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (Omega22.scale_atTop ht))
  filter_upwards [H,atom_cost ht he hs,t.eventually_gt_atTop 1] with X h ha hl
  obtain ⟨Q,hQ,hP⟩ := h
  refine ⟨Q,hQ,?_⟩
  intro a hi hg
  obtain ⟨p⟩ := hP a hi hg
  let := p.group
  let := p.fin
  have hd : (0:ℝ) < Fintype.card p.G := by exact_mod_cast Fintype.card_pos
  exact ⟨p.complete hl (ha _ _ hd p.hpos p.groupSize p.decay)⟩

theorem count_of_mixing {c τ η θ C : ℝ}
    (ht : 0 < τ) (ht1 : τ < 1) (hθ : θ < τ) (hs : τ+η < 1)
    (hc : 0 < c) (hu : UniformCube rWeight)
    (hm : SmoothMoments (level θ) c rWeight)
    (hp : MixingSupply (level θ) c τ η θ C)
    (hη : 0 < η) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∃ (G : Finset ℕ) (Q : ℕ → ℕ) (V : ℕ → Finset ℕ),
      G ⊆ Icc 1 (scale τ X) ∧ (((Icc 1 (scale τ X) \ G).card : ℝ) ≤ ε * scale τ X) ∧
      (↑G : Set ℕ).PairwiseDisjoint V ∧
      ∀ a ∈ G, (X:ℝ)^(1-τ-η) ≤ (V a).card ∧ ((V a).card:ℝ) ≤ (X:ℝ)^(1-τ+η) ∧
        ∀ n ∈ V a, (X:ℝ)^(1-η) ≤ n ∧
          |(n.primeFactors.card:ℝ)-1-(scale τ X:ℝ)^τ| ≤ (1/log (scale τ X))*(scale τ X:ℝ)^τ ∧
          Capped (scale τ X) a (Q a) X (exactLow τ (scale τ X)) (exactHigh τ (scale τ X)) n :=
  exact_sandwich ht hη (toModel hc hu hm)
    (inner_of_pruned ht ht1.le hθ (prune_of_mix ht hη hs hp)) ε hε

theorem density_of_mixing {c τ η θ C : ℝ}
    (ht : 247/250 < τ) (hη : 0 < η) (hs : τ+η < 1) (hθ : θ < τ)
    (hc : 0 < c) (hu : UniformCube rWeight)
    (hm : SmoothMoments (level θ) c rWeight)
    (hp : MixingSupply (level θ) c τ η θ C) :
    Tendsto (fun N : ℕ => ((Densita.good (247 / 250) N).card : ℝ) / N) atTop (nhds 1) :=
  Densita.inner_247 ht hη hs (toModel hc hu hm)
    (inner_of_pruned (by linarith) (by linarith) hθ (prune_of_mix (by linarith) hη hs hp))


#print axioms count_of_mixing
#print axioms density_of_mixing
#check @count_of_mixing
#check @density_of_mixing
end Korselt.Almost
