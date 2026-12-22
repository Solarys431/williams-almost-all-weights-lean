module

public import BandReplacement
public import PeriodMass

@[expose] public section
noncomputable section
namespace Korselt.Almost
open Finset
open scoped Classical
set_option autoImplicit false

open Filter Real

/-- Only one centered sequence; no simultaneous shifts here. -/
def SmoothCube (z : ℕ → ℝ) (ρ : ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → ∀ᶠ Y : ℕ in atTop,
    ∃ q : ℕ, 4*Y < q ∧ q ≤ 24*Y ∧
      ∃ _ : NeZero q, thirdMean (centered Y q (z Y) ρ) ≤ t^8

def meanTarget (w Y : ℕ) (ρ : ℝ) :=
  ρ^2 * ∑ m ∈ Ioc (2*Y) (3*Y), rWeight w m

theorem onewheel {z : ℕ → ℝ} {ρ : ℝ} (hr : |ρ| ≤ 1) (H : SmoothCube z ρ)
    (w : ℕ) (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ Y : ℕ in atTop,
      ∑ a ∈ Icc 1 Y, |periodicCount z rWeight w Y a - meanTarget w Y ρ| ≤ δ*(Y:ℝ)^2 := by
  let L := normalizer w
  have hp : 0 < L := norm_pos w
  let v (i : ℕ) := rWeight w i / L
  have hv (i : ℕ) : |v i| ≤ 1 := by
    obtain ⟨hl,hu⟩ := rw_bounds w i
    unfold v
    rw [abs_of_nonneg (div_nonneg hl hp.le),div_le_iff₀ hp,one_mul]
    exact hu
  let t := δ / (1152*L)
  have ht : 0 < t := by unfold t; positivity
  filter_upwards [H t ht] with Y h
  obtain ⟨q,hlo,hhi,hne,he⟩ := h
  have hq : (q:ℝ) ≤ 24*Y := by exact_mod_cast hhi
  have heq (a : ℕ) : periodicCount z rWeight w Y a - meanTarget w Y ρ =
      L * (shifted Y a (z Y) v - ρ^2 * ∑ m ∈ Ioc (2*Y) (3*Y), v m) := by
    unfold periodicCount meanTarget shifted v
    simp_rw [← mul_div_assoc, ← sum_div]
    field_simp
  have hsum := band_replace hlo (z Y) ρ v hv hr ht.le he
  simp_rw [heq,abs_mul,abs_of_pos hp,← mul_sum]
  apply le_trans (mul_le_mul_of_nonneg_left hsum hp.le)
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) hq 2) (by positivity : 0 ≤ 2*t)) hp.le)
  unfold t
  exact le_of_eq (by field_simp; ring)

#print axioms onewheel
end Korselt.Almost
