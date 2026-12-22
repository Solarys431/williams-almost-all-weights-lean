module

public import RowCap
public import ThreeInputs

@[expose] public section
noncomputable section
namespace Korselt.Almost
open Finset Filter Real
set_option autoImplicit false

def BoundedMix (τ η θ C β : ℝ) : Prop :=
  ∀ᶠ X : ℕ in atTop, let Y := scale τ X; ∀ (a q M : ℕ) [NeZero M] (P : Finset ℕ),
    Pool Y a q P → M = q^2-a^2 →
    (∀ p ∈ P, IsUnit (p : ZMod M)) → RowCap Y M P →
    (Y:ℝ)^β ≤ P.card → log q ≤ C*(Y:ℝ)^θ*log Y →
    Nonempty (Mixing Y a q X τ η (C*(Y:ℝ)^θ*log Y))

theorem units_of_rows (grh : Ipotesi.GRH) {τ θ β η : ℝ} (ht : 0 < θ)
    (htau : 0 < τ) (hb : 1/2+θ < β) (hb1 : β < 1)
    (cut : BoundedMix τ η θ (classConst θ) β) :
    UnitMix τ η θ (classConst θ) β := by
  have hc : 0 < classConst θ := by unfold classConst; positivity
  filter_upwards [cut,(Omega22.scale_atTop htau).eventually
    (row_cap_grh grh ht hb hb1 hc)] with X h hr
  intro Y a q P pool hu hN hq
  have hpos : a^2 < q^2 := Nat.pow_lt_pow_left (Scarto.a_lt_q pool) (by decide)
  have : NeZero (q^2-a^2) := ⟨(Nat.sub_pos_of_lt hpos).ne'⟩
  exact h a q _ P pool rfl hu (hr pool (Nat.sub_le _ _) hN hq) hN hq

#print axioms units_of_rows

theorem count_after_law {c τ η θ β : ℝ}
    (ht : 0 < τ) (ht1 : τ < 1) (hθ : θ < τ) (hs : τ+η < 1)
    (hc : 0 < c) (hu : UniformCube rWeight)
    (hm : LocalLimits (level θ) c)
    (grh : Ipotesi.GRH) (htheta : 0 < θ) (hb : 1/2+θ < β) (hb1 : β < 1)
    (cut : BoundedMix τ η θ (classConst θ) β)
    (hη : 0 < η) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∃ (G : Finset ℕ) (Q : ℕ → ℕ) (V : ℕ → Finset ℕ),
      G ⊆ Icc 1 (scale τ X) ∧ (((Icc 1 (scale τ X) \ G).card : ℝ) ≤ ε * scale τ X) ∧
      (↑G : Set ℕ).PairwiseDisjoint V ∧
      ∀ a ∈ G, (X:ℝ)^(1-τ-η) ≤ (V a).card ∧ ((V a).card:ℝ) ≤ (X:ℝ)^(1-τ+η) ∧
        ∀ n ∈ V a, (X:ℝ)^(1-η) ≤ n ∧
          |(n.primeFactors.card:ℝ)-1-(scale τ X:ℝ)^τ| ≤ (1/log (scale τ X))*(scale τ X:ℝ)^τ ∧
          Capped (scale τ X) a (Q a) X (exactLow τ (scale τ X)) (exactHigh τ (scale τ X)) n :=
  count_three ht ht1 hθ hs hc hu hm grh htheta (by linarith : θ ≤ β) hb1
    (units_of_rows grh htheta ht hb hb1 cut) hη ε hε

theorem density_after_law {c τ η θ β : ℝ}
    (ht : 247/250 < τ) (hη : 0 < η) (hs : τ+η < 1) (hθ : θ < τ)
    (hc : 0 < c) (hu : UniformCube rWeight)
    (hm : LocalLimits (level θ) c)
    (grh : Ipotesi.GRH) (htheta : 0 < θ) (hb : 1/2+θ < β) (hb1 : β < 1)
    (cut : BoundedMix τ η θ (classConst θ) β) :
    Tendsto (fun N : ℕ => ((Densita.good (247 / 250) N).card : ℝ) / N) atTop (nhds 1) :=
  density_three ht hη hs hθ hc hu hm grh htheta (by linarith : θ ≤ β) hb1
    (units_of_rows grh htheta (by linarith) hb hb1 cut)

#print axioms count_after_law
#print axioms density_after_law
#check @count_after_law
#check @density_after_law
end Korselt.Almost
