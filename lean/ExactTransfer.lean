module

public import ExactWindow

@[expose] public section
noncomputable section
namespace Korselt.Almost
open Finset Filter Real
open scoped Classical
set_option autoImplicit false

def InnerSupply (z : ℕ → ℝ) (c τ η : ℝ) : Prop :=
  ∀ᶠ X : ℕ in atTop, ∃ Q : ℕ → ℕ, Set.InjOn Q (↑(Icc 1 (scale τ X)) : Set ℕ) ∧
    ∀ a ∈ Icc 1 (scale τ X), Eligible (scale τ X) a (z (scale τ X)) (c * scale τ X) →
      Nonempty (Spectral (scale τ X) a (Q a) X (exactLow τ (scale τ X)) (exactHigh τ (scale τ X))
        ((X:ℝ)^(1-τ-η)))

theorem inner_lower {z : ℕ → ℝ} {c τ η : ℝ} (H : Model z c)
    (ht : Tendsto (scale τ) atTop atTop) (choices : InnerSupply z c τ η)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∃ (G : Finset ℕ) (Q : ℕ → ℕ) (V : ℕ → Finset ℕ),
      G ⊆ Icc 1 (scale τ X) ∧ (((Icc 1 (scale τ X) \ G).card : ℝ) ≤ ε * scale τ X) ∧
      (↑G : Set ℕ).PairwiseDisjoint V ∧
      ∀ a ∈ G, (X:ℝ)^(1-τ-η) ≤ (V a).card ∧
        ∀ n ∈ V a, Capped (scale τ X) a (Q a) X (exactLow τ (scale τ X)) (exactHigh τ (scale τ X)) n := by
  filter_upwards [ht.eventually (many_fibres H ε hε), choices] with X he hX
  let Y := scale τ X
  obtain ⟨Q,hQ,hD⟩ := hX
  let G := (Icc 1 Y).filter (fun a => Eligible Y a (z Y) (c*Y))
  have sub : G ⊆ Icc 1 Y := filter_subset _ _
  have hall (a : ℕ) : ∃ V : Finset ℕ, a ∈ G → (X:ℝ)^(1-τ-η) ≤ V.card ∧
      ∀ n ∈ V, Capped Y a (Q a) X (exactLow τ Y) (exactHigh τ Y) n := by
    by_cases ha : a ∈ G
    · obtain ⟨D⟩ := hD a (sub ha) (mem_filter.mp ha).2
      obtain ⟨V,hV⟩ := D.count
      exact ⟨V,fun _ => hV⟩
    · exact ⟨∅,fun h => False.elim (ha h)⟩
  choose V hV using hall
  refine ⟨G,Q,V,sub,?_,?_,hV⟩
  · refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) he
    intro a ha
    obtain ⟨hi,hh⟩ := mem_sdiff.mp ha
    exact mem_filter.mpr ⟨hi,fun hg => hh (mem_filter.mpr ⟨hi,hg⟩)⟩
  · intro a ha b hb hne
    exact disjoint_left.mpr fun {n} hn hn' =>
      hne (hQ (sub ha) (sub hb) (big_unique ((hV a ha).2 n hn) ((hV b hb).2 n hn')))

theorem exact_sandwich {z : ℕ → ℝ} {c τ η : ℝ} (hτ : 0 < τ) (hη : 0 < η)
    (H : Model z c) (D : InnerSupply z c τ η) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∃ (G : Finset ℕ) (Q : ℕ → ℕ) (V : ℕ → Finset ℕ),
      G ⊆ Icc 1 (scale τ X) ∧ (((Icc 1 (scale τ X) \ G).card : ℝ) ≤ ε * scale τ X) ∧
      (↑G : Set ℕ).PairwiseDisjoint V ∧
      ∀ a ∈ G, (X:ℝ)^(1-τ-η) ≤ (V a).card ∧ ((V a).card:ℝ) ≤ (X:ℝ)^(1-τ+η) ∧
        ∀ n ∈ V a, (X:ℝ)^(1-η) ≤ n ∧
          |(n.primeFactors.card:ℝ)-1-(scale τ X:ℝ)^τ| ≤ (1/log (scale τ X))*(scale τ X:ℝ)^τ ∧
          Capped (scale τ X) a (Q a) X (exactLow τ (scale τ X)) (exactHigh τ (scale τ X)) n := by
  filter_upwards [inner_lower H (Omega22.scale_atTop hτ) D ε hε,
    upper_for_family τ η hτ hη, large_values hτ η hη] with X h hu hlarge
  obtain ⟨G,Q,V,hs,hh,hd,hV⟩ := h
  refine ⟨G,Q,V,hs,hh,hd,?_⟩
  intro a ha
  obtain ⟨hl,hv⟩ := hV a ha
  refine ⟨hl,hu _ ?_,fun n hn => ⟨hlarge _ _ _ _ (weaken (hv n hn)),exact_range (hv n hn),hv n hn⟩⟩
  intro n hn
  obtain ⟨hstr,hX,hk,_⟩ := weaken (hv _ hn)
  have hn1 := hstr.1.2.1.2.1
  exact ⟨by omega,hX,by omega⟩


#print axioms exact_sandwich
#check @exact_sandwich
end Korselt.Almost
