module

public import InitialCompare
public import FriablePass
public import CubeConclusion

@[expose] public section
noncomputable section
namespace Korselt.Almost
open Finset
open scoped Classical
set_option autoImplicit false
namespace Window

open Filter Real

theorem integer_supply {z : ℕ → ℝ} {ρ : ℝ} (hr : 0 < ρ) (hr1 : ρ ≤ 1)
    (hu : InitialU3 rWeight) (hf : FriableForms z ρ) :
    AlmostSupply z (ρ^2/2) := by
  intro ε hε
  let δ := ε * ρ^2 / 8
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨w, hw⟩ := initial_comparison z hu δ hd
  filter_upwards [hw,onewheel ((abs_of_pos hr).trans_le hr1) (friable_pass ((abs_of_pos hr).trans_le hr1) hf).cube w δ hd,
    eventually_ge_atTop (4*wheel w), eventually_ge_atTop 1] with Y H H' hY hY'
  let bad := (Icc 1 Y).filter (fun a => ¬ Eligible Y a (z Y) (ρ^2/2*Y))
  have hy : (0:ℝ) < Y := by exact_mod_cast hY'
  have ht : ρ^2 * Y / 2 ≤ meanTarget w Y ρ := by
    unfold meanTarget
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (mass_band w Y hY) (sq_nonneg _)
  let F (a : ℕ) := |logMass Y a (z Y) - meanTarget w Y ρ|
  have hl (a : ℕ) (ha : a ∈ bad) : ρ^2*Y/4 ≤ F a := by
    have hg : logMass Y a (z Y) < (ρ^2/2*Y)/2 :=
      lt_of_not_ge (fun hh => (mem_filter.mp ha).2 (mass_to_supply hh))
    unfold F
    linarith [neg_le_abs (logMass Y a (z Y) - meanTarget w Y ρ)]
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < ρ^2*Y/4 by positivity)
  calc
    _ = ∑ _a ∈ bad, ρ^2 * Y / 4 := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ a ∈ bad, F a := sum_le_sum hl
    _ ≤ ∑ a ∈ Icc 1 Y, F a := sum_le_sum_of_subset_of_nonneg
      (filter_subset _ _) (fun _ _ _ => abs_nonneg _)
    _ ≤ ∑ a ∈ Icc 1 Y, (|logMass Y a (z Y) - periodicCount z rWeight w Y a| +
        |periodicCount z rWeight w Y a - meanTarget w Y ρ|) :=
      sum_le_sum (fun _ _ => abs_sub_le _ _ _)
    _ ≤ δ * (Y:ℝ)^2 + δ * (Y:ℝ)^2 := by rw [sum_add_distrib]; exact add_le_add H H'
    _ = _ := by unfold δ; ring

theorem integer_density (grh : Ipotesi.GRH) {θ ρ : ℝ} (ht : 0 < θ) (hlt : θ < 1 / 2)
    (hr : 0 < ρ) (hr1 : ρ ≤ 1) (hu : InitialU3 rWeight) (hf : FriableForms (level θ) ρ) :
    Tendsto (fun N : ℕ => ((Densita.good (247 / 250) N).card : ℝ) / N) atTop (nhds 1) :=
  density_from_fibres grh (by positivity) ht hlt (integer_supply hr hr1 hu hf)

theorem integer_count (grh : Ipotesi.GRH) {θ ρ τ η : ℝ}
    (ht : 0 < θ) (hlt : θ < 1 / 2) (hθ : θ < τ)
    (he : 0 < η) (hs : τ+η < 1) (hr : 0 < ρ) (hr1 : ρ ≤ 1)
    (hu : InitialU3 rWeight) (hf : FriableForms (level θ) ρ)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∃ (G : Finset ℕ) (Q : ℕ → ℕ) (V : ℕ → Finset ℕ),
      G ⊆ Icc 1 (scale τ X) ∧ (((Icc 1 (scale τ X) \ G).card : ℝ) ≤ ε * scale τ X) ∧
      (↑G : Set ℕ).PairwiseDisjoint V ∧
      ∀ a ∈ G, (X:ℝ)^(1-τ-η) ≤ (V a).card ∧ ((V a).card:ℝ) ≤ (X:ℝ)^(1-τ+η) ∧
        ∀ n ∈ V a, (X:ℝ)^(1-η) ≤ n ∧
          |(n.primeFactors.card:ℝ)-1-(scale τ X:ℝ)^τ| ≤ (1/log (scale τ X))*(scale τ X:ℝ)^τ ∧
          Capped (scale τ X) a (Q a) X (exactLow τ (scale τ X)) (exactHigh τ (scale τ X)) n :=
  count_from_fibres grh (by positivity) ht hlt hθ he hs (integer_supply hr hr1 hu hf) ε hε

#print axioms integer_density
#print axioms integer_count
#check @integer_density
#check @integer_count
#print axioms integer_supply
end Window
end Korselt.Almost
