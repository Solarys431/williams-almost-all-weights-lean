module

public import SparseDensity

@[expose] public section
noncomputable section
namespace Korselt.Almost
open Finset Filter Real
open scoped Classical
set_option autoImplicit false

def NearFull (θ : ℝ) : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 → SparseFibre (level θ) α

theorem count_near (grh : Ipotesi.GRH) {θ τ η : ℝ}
    (ht : 0 < θ) (hlt : θ < 1 / 2) (hθ : θ < τ)
    (he : 0 < η) (hs : τ+η < 1) (H : NearFull θ)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∃ (G : Finset ℕ) (Q : ℕ → ℕ) (V : ℕ → Finset ℕ),
      G ⊆ Icc 1 (scale τ X) ∧ (((Icc 1 (scale τ X) \ G).card : ℝ) ≤ ε * scale τ X) ∧
      (↑G : Set ℕ).PairwiseDisjoint V ∧
      ∀ a ∈ G, (X:ℝ)^(1-τ-η) ≤ (V a).card ∧ ((V a).card:ℝ) ≤ (X:ℝ)^(1-τ+η) ∧
        ∀ n ∈ V a, (X:ℝ)^(1-η) ≤ n ∧
          |(n.primeFactors.card:ℝ)-1-(scale τ X:ℝ)^τ| ≤ (1/log (scale τ X))*(scale τ X:ℝ)^τ ∧
          Capped (scale τ X) a (Q a) X (exactLow τ (scale τ X)) (exactHigh τ (scale τ X)) n :=
 by
  obtain ⟨α,ha,ha1,D⟩ := sparse_choice grh ht hlt hθ he hs
  exact exact_sparse (ht.trans hθ) he (H α ha ha1) D ε hε

theorem density_threshold (grh : Ipotesi.GRH) {θ : ℝ} (ht : 0 < θ) (hlt : θ < 1/2) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧
      (SparseFibre (level θ) α →
       Tendsto (fun N : ℕ => ((Densita.good (247 / 250) N).card : ℝ) / N) atTop (nhds 1)) := by
  obtain ⟨α,ha,ha1,D⟩ := sparse_choice (τ:=99/100) (η:=1/200)
    grh ht hlt (by linarith) (by norm_num) (by norm_num)
  exact ⟨α,ha,ha1,fun H => Densita.sparse_247 (by norm_num) (by norm_num)
    (by norm_num) H D⟩

#print axioms count_near
#print axioms density_threshold
#check @count_near
#check @density_threshold
end Korselt.Almost
