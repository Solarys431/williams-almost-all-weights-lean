module

public import Reservoir
public import EsponenteOmega

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Korselt.Almost
open Finset Filter Real
open scoped Classical

/-- Absorb rounding by moving the exponent, not by dropping the floor. -/
theorem upper_rounded (τ : ℝ) (hτ : 0 < τ) (k : ℕ → ℕ)
    (hk : ∀ t : ℝ, 0 < t → t < τ →
      ∀ᶠ X : ℕ in atTop, t * log X / log (log X) ≤ k X) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ((Omega22.molti X (k X)).card : ℝ) ≤
      (X : ℝ) ^ (1-τ+ε) := by
  let d := min (ε/2) (τ/2)
  have hd : 0 < d := lt_min (by linarith) (by linarith)
  have hd1 : d ≤ ε/2 := min_le_left _ _
  have hd2 : d ≤ τ/2 := min_le_right _ _
  have ht : 0 < τ-d := by linarith
  filter_upwards [Omega22.esponente_omega (τ-d) (ε-d) ht (by linarith),
    hk (τ-d) ht (by linarith)] with X bound hX
  rw [show 1-τ+ε = 1-(τ-d)+(ε-d) by ring]
  exact bound _ hX

def scale (τ : ℝ) (X : ℕ) :=
  ⌊(τ * log X / log (log X)) ^ (1/τ)⌋₊

def low (τ : ℝ) (Y : ℕ) := ⌊(1 - 1 / log Y) * (Y:ℝ)^τ⌋₊
def high (τ : ℝ) (Y : ℕ) := ⌈(1 + 1 / log Y) * (Y:ℝ)^τ⌉₊

/-- The arithmetic and sampling input is NOT discharged in this file.
The cardinality lower bound is not a field of Draw. -/
def DrawSupply (z : ℕ → ℝ) (c τ η : ℝ) : Prop :=
  ∀ᶠ X : ℕ in atTop, ∃ Q : ℕ → ℕ, Set.InjOn Q (↑(Icc 1 (scale τ X)) : Set ℕ) ∧
    ∀ a ∈ Icc 1 (scale τ X), Eligible (scale τ X) a (z (scale τ X)) (c * scale τ X) →
      Nonempty (Draw (scale τ X) a (Q a) X (low τ (scale τ X)) (high τ (scale τ X))
        ((X:ℝ)^(1-τ-η)))

theorem lower_from_inputs {z : ℕ → ℝ} {c τ η : ℝ} (H : Model z c)
    (ht : Tendsto (scale τ) atTop atTop) (choices : DrawSupply z c τ η)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∃ (G : Finset ℕ) (Q : ℕ → ℕ) (V : ℕ → Finset ℕ),
      G ⊆ Icc 1 (scale τ X) ∧ (((Icc 1 (scale τ X) \ G).card : ℝ) ≤ ε * scale τ X) ∧
      (↑G : Set ℕ).PairwiseDisjoint V ∧
      ∀ a ∈ G, (X:ℝ)^(1-τ-η) ≤ (V a).card ∧
        ∀ n ∈ V a, Capped (scale τ X) a (Q a) X (low τ (scale τ X)) (high τ (scale τ X)) n := by
  filter_upwards [ht.eventually (many_fibres H ε hε), choices] with X he hX
  let Y := scale τ X
  obtain ⟨Q,hQ,hD⟩ := hX
  let G := (Icc 1 Y).filter (fun a => Eligible Y a (z Y) (c*Y))
  have sub : G ⊆ Icc 1 Y := filter_subset _ _
  have hall (a : ℕ) : ∃ V : Finset ℕ, a ∈ G → (X:ℝ)^(1-τ-η) ≤ V.card ∧
      ∀ n ∈ V, Capped Y a (Q a) X (low τ Y) (high τ Y) n := by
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

#print axioms upper_rounded
#print axioms lower_from_inputs
#check @lower_from_inputs
end Korselt.Almost
