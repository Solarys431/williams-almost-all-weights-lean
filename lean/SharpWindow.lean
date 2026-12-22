module

public import AlmostWindow
public import ScaleOmega
public import FourierTransfer
public import ShiftMean

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace Korselt.Almost
open Finset Filter Real
open scoped Classical

/-- Sharp upper exponent on the actual rounded scale, for integer X.
No assumptions from analytic number theory or from a selection model. -/
theorem sharp_upper (τ ε : ℝ) (hτ : 0 < τ) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ((Omega22.molti X (low τ (scale τ X))).card : ℝ) ≤
      (X:ℝ)^(1-τ+ε) :=
  upper_rounded τ hτ _ (Omega22.low_eventually hτ) ε hε

theorem upper_for_family (τ ε : ℝ) (hτ : 0 < τ) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ V : Finset ℕ,
    (∀ n ∈ V, 0 < n ∧ n ≤ X ∧ low τ (scale τ X) ≤ n.primeFactors.card) →
    (V.card:ℝ) ≤ (X:ℝ)^(1-τ+ε) := by
  filter_upwards [sharp_upper τ ε hτ hε] with X hX
  intro V hV
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) hX
  intro n hn
  obtain ⟨hl,hu,hk⟩ := hV n hn
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hl,hu⟩,hk⟩

/-- Conditional core: abstract analytic model and sampling certificates.
The upper bound is also available on its own as sharp_upper. -/
theorem sandwich {z : ℕ → ℝ} {c τ η : ℝ} (hτ : 0 < τ) (hη : 0 < η)
    (H : Model z c) (D : DrawSupply z c τ η) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∃ (G : Finset ℕ) (Q : ℕ → ℕ) (V : ℕ → Finset ℕ),
      G ⊆ Icc 1 (scale τ X) ∧ (((Icc 1 (scale τ X) \ G).card : ℝ) ≤ ε * scale τ X) ∧
      (↑G : Set ℕ).PairwiseDisjoint V ∧
      ∀ a ∈ G, (X:ℝ)^(1-τ-η) ≤ (V a).card ∧ ((V a).card:ℝ) ≤ (X:ℝ)^(1-τ+η) ∧
        ∀ n ∈ V a, Capped (scale τ X) a (Q a) X (low τ (scale τ X)) (high τ (scale τ X)) n := by
  filter_upwards [lower_from_inputs H (Omega22.scale_atTop hτ) D ε hε,
    upper_for_family τ η hτ hη] with X h hu
  obtain ⟨G,Q,V,hs,hh,hd,hV⟩ := h
  refine ⟨G,Q,V,hs,hh,hd,?_⟩
  intro a ha
  obtain ⟨hl,hv⟩ := hV a ha
  refine ⟨hl,hu _ ?_,hv⟩
  intro n hn
  obtain ⟨hstr,hX,hk,_⟩ := hv _ hn
  have hn1 := hstr.1.2.1.2.1
  exact ⟨by omega,hX,by omega⟩

#print axioms sharp_upper
#print axioms upper_for_family
#print axioms sandwich
#check @sharp_upper
#check @sandwich
#print axioms mean_shift_error
#print axioms pooled_count
#print axioms finite_transfer
#print axioms Omega22.conteggio_omega
#print axioms Omega22.esponente_omega
end Korselt.Almost
