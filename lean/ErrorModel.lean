module

public import BandToCube

@[expose] public section
noncomputable section
namespace Korselt.Almost
open Finset Filter Real
open ArithmeticFunction hiding log id
open scoped Classical
set_option autoImplicit false

theorem powers_small (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ Y : ℕ in atTop, ∀ a ≤ Y, ∀ z : ℝ,
      |shifted Y a z vonMangoldt - logMass Y a z| ≤ δ * (Y:ℝ) := by
  obtain ⟨C,hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  have ht := (tendsto_rpow_atTop (show (0:ℝ) < 1 / 2 by norm_num)).comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)
  filter_upwards [ht.eventually_ge_atTop (C * √3 / δ)] with Y hY
  intro a ha z
  apply (power_error ha z).trans
  apply (hC _).trans
  push_cast
  rw [sqrt_mul (by norm_num : (0:ℝ) ≤ 3),← mul_assoc]
  have hs : C * √3 / δ ≤ √(Y:ℝ) := by rw [sqrt_eq_rpow (Y:ℝ)]; exact hY
  calc
    _ ≤ (√(Y:ℝ) * δ) * √(Y:ℝ) :=
      mul_le_mul_of_nonneg_right ((div_le_iff₀ hd).mp hs) (sqrt_nonneg _)
    _ = _ := by rw [mul_comm _ δ,mul_assoc,mul_self_sqrt (by positivity)]

def diffWeight (w : ℕ → ℝ) (n : ℕ) := vonMangoldt n - w n

theorem difference (Y a : ℕ) (z : ℝ) (w : ℕ → ℝ) :
    shifted Y a z (diffWeight w) = shifted Y a z vonMangoldt - shifted Y a z w := by
  simp only [shifted,diffWeight,mul_sub,sum_sub_distrib]

/-- A fixed comparison weight for each precision. No dependence on the shift. -/
def UniformCube (w : ℕ → ℕ → ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → ∃ W : ℕ, ∀ᶠ Y : ℕ in atTop,
    ∃ q : ℕ, 4*Y < q ∧ q ≤ 24*Y ∧
      ∃ _ : NeZero q, cubeMean (onBand Y q (diffWeight (w W))) ≤ t^8

#print axioms powers_small
end Korselt.Almost
