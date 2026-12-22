module

public import WheelSplit

@[expose] public section
noncomputable section
namespace Korselt.Almost
open Finset Filter Real
open scoped Classical
set_option autoImplicit false

def LocalLimits (z : ℕ → ℝ) (c : ℝ) : Prop :=
  ∀ w : ℕ, ∀ b ∈ units w, ∀ δ : ℝ, 0 < δ → ∀ᶠ Y : ℕ in atTop,
    (c-δ)*(Y:ℝ)^2 ≤ (wheel w:ℝ) * firstMass Y (localCount z w b Y) ∧
    (wheel w:ℝ)^2 * secondMass Y (localCount z w b Y) ≤ (c^2+δ)*(Y:ℝ)^3

theorem normalization (w : ℕ) :
    normalizer w * (units w).card = wheel w := by
  rw [units_size, normalizer,div_mul_cancel₀]
  exact_mod_cast (Nat.totient_pos.mpr (wheel_pos w)).ne'

theorem square_avg (z : ℕ → ℝ) (w Y a : ℕ) :
    ((units w).card:ℝ) * (periodicCount z rWeight w Y a)^2 ≤
    ∑ r ∈ units w, (wheel w:ℝ)^2 * (localCount z w r Y a)^2 := by
  let f (r : ℕ) := localCount z w r Y a
  have hh := sum_mul_sq_le_sq_mul_sq (units w) (fun _ => (1:ℝ)) f
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at hh
  rw [split_classes,← mul_sum,← normalization w]
  apply le_trans _ (mul_le_mul_of_nonneg_left hh
    (show 0 ≤ normalizer w ^ 2 * (units w).card by positivity) |>.trans_eq
      (show _ = (normalizer w * ((units w).card:ℝ))^2 *
        ∑ r ∈ units w, f r ^ 2 by ring))
  unfold f
  exact le_of_eq (by ring)

theorem moments_of_local {z : ℕ → ℝ} {c : ℝ} (h : LocalLimits z c) :
    SmoothMoments z c rWeight := by
  intro w δ hd
  have hw : (0:ℝ) < wheel w := by exact_mod_cast wheel_pos w
  have hu : (0:ℝ) < (units w).card := by
    rw [units_size]
    exact_mod_cast Nat.totient_pos.mpr (wheel_pos w)
  have he := (eventually_all_finset (units w)).mpr (fun b hb => h w b hb δ hd)
  filter_upwards [he] with Y H
  constructor
  · have hh := sum_le_sum (s:=units w) (fun b hb => (H b hb).1)
    rw [sum_const,nsmul_eq_mul,← mul_sum] at hh
    unfold firstMass
    simp_rw [split_classes]
    rw [← mul_sum, sum_comm]
    have hn : 0 ≤ normalizer w := by rw [normalizer,← units_size]; positivity
    apply le_of_mul_le_mul_left _ hw
    apply le_trans _ (le_trans (mul_le_mul_of_nonneg_left hh hn) (le_of_eq (by
      unfold firstMass
      ring)))
    rw [← mul_assoc,normalization]
    exact le_of_eq (by ring)
  · have hh := sum_le_sum (s:=units w) (fun b hb => (H b hb).2)
    rw [sum_const,nsmul_eq_mul] at hh
    have e := sum_le_sum (s:=Icc 1 Y) (fun a _ => square_avg z w Y a)
    rw [← mul_sum,sum_comm] at e
    unfold secondMass at hh
    simp_rw [mul_sum] at hh
    apply le_of_mul_le_mul_left _ hu
    exact e.trans (hh.trans_eq (by ring))

#print axioms moments_of_local
end Korselt.Almost
