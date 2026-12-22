module

public import Transfer

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Korselt.Almost
open Finset Filter Real
open scoped Classical

def firstMass (Y : ℕ) (B : ℕ → ℝ) := ∑ a ∈ Icc 1 Y, B a
def secondMass (Y : ℕ) (B : ℕ → ℝ) := ∑ a ∈ Icc 1 Y, B a ^ 2
def discrepancy (Y : ℕ) (z : ℝ) (B : ℕ → ℝ) :=
  ∑ a ∈ Icc 1 Y, |logMass Y a z - B a|

/-- Model moments, transfer error and the order of the two limits.
The index W here can simply be the prime cutoff w in the Cramer model. -/
structure Model (z : ℕ → ℝ) (c : ℝ) where
  B : ℕ → ℕ → ℕ → ℝ
  pos : 0 < c
  moments : ∀ W : ℕ, ∀ δ : ℝ, 0 < δ → ∀ᶠ Y : ℕ in atTop,
    ((Icc 1 Y).card:ℝ) * (c*Y) - δ*(Y:ℝ)^2 ≤ firstMass Y (B W Y) ∧
    secondMass Y (B W Y) ≤ ((Icc 1 Y).card:ℝ) * (c*Y)^2 + δ*(Y:ℝ)^3
  compare : ∀ δ : ℝ, 0 < δ → ∃ W : ℕ, ∀ᶠ Y : ℕ in atTop,
    discrepancy Y (z Y) (B W Y) ≤ δ*(Y:ℝ)^2

/-- Exceptional fraction can be made arbitrarily small. -/
theorem rare {z : ℕ → ℝ} {c : ℝ} (H : Model z c)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ Y : ℕ in atTop, (((Icc 1 Y).filter fun a =>
      logMass Y a (z Y) < (c*Y)/2).card : ℝ) ≤ ε * Y := by
  have hc := H.pos
  let δ := ε*c^2/(16+36*c)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨W,hW⟩ := H.compare δ hd
  filter_upwards [hW,H.moments W δ hd,eventually_ge_atTop (1:ℕ)] with Y h1 h2 hY
  have hy : 0 < (Y:ℝ) := by exact_mod_cast hY
  have he : δ * (16 + 36*c) = ε*c^2 := by
    unfold δ
    exact div_mul_cancel₀ _ (by positivity)
  have eq : 4*(c*Y)*(δ*(Y:ℝ)^2) + 16*(δ*(Y:ℝ)^3 + 2*(c*Y)*(δ*(Y:ℝ)^2))
      = ε * Y * (c*Y)^2 := by
    linear_combination (Y:ℝ)^3 * he
  apply le_of_mul_le_mul_right _ (pow_pos (mul_pos hc hy) 2)
  exact (exceptional_bound (Icc 1 Y) (fun a => logMass Y a (z Y)) (H.B W Y)
    (mul_pos hc hy) h2.1 h2.2 h1).trans_eq eq

theorem many_fibres {z : ℕ → ℝ} {c : ℝ} (H : Model z c)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ Y : ℕ in atTop, (((Icc 1 Y).filter fun a =>
      ¬ Eligible Y a (z Y) (c*Y)).card : ℝ) ≤ ε * Y := by
  filter_upwards [rare H ε hε] with Y h
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) h
  intro a ha
  obtain ⟨hi,hh⟩ := mem_filter.mp ha
  exact mem_filter.mpr ⟨hi,lt_of_not_ge fun hge => hh (mass_to_supply hge)⟩

#print axioms rare
#print axioms many_fibres
end Korselt.Almost
