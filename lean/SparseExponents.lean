module

public import SparsePruning

@[expose] public section
noncomputable section
namespace Korselt.Almost
open Finset Filter Real
open scoped Classical
set_option autoImplicit false

theorem sparse_exponents (grh : Ipotesi.GRH) {θ τ η : ℝ}
    (ht : 0 < θ) (ht' : θ < 1/2) (hθ : θ < τ)
    (he : 0 < η) (hs : τ+η < 1) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∃ k : ℕ, SparsePrune α τ η θ (classConst θ) k := by
  let δ := (τ-θ)/8
  let β := 1 - min δ (min (η/8) (1/2-θ))/2
  have hd : 0 < δ := by unfold δ; linarith
  obtain ⟨hl,hu,hv,hw⟩ :
      1/2+θ < β ∧ β < 1 ∧ 1 < β+δ ∧ 1-β < η/8 := by
    have hh := lt_min hd (lt_min (by positivity : 0 < η/8) (by linarith : 0 < 1/2-θ))
    have h1 := min_le_left δ (min (η/8) (1/2-θ))
    have h2 := min_le_right δ (min (η/8) (1/2-θ))
    have h3 := min_le_left (η/8) (1/2-θ)
    have h4 := min_le_right (η/8) (1/2-θ)
    unfold β
    constructor
    · linarith
    exact ⟨by linarith,by linarith,by linarith⟩
  have hτ : 0 < τ := ht.trans hθ
  let α := (1+β)/2
  let d := (α-β)/4
  have hd' : 0 < d := by unfold d α; linarith
  obtain ⟨k,hk⟩ := exists_nat_gt (3/d)
  have he' := (div_lt_iff₀ hd').mp hk
  refine ⟨α,by unfold α; linarith, by unfold α; linarith,k,?_⟩
  exact sparse_prune hτ hd' (by linarith) (by linarith : θ ≤ β)
    (by unfold d α; linarith)
    (units_of_rows grh ht hτ hl hu (bounded_mix_proved hτ (by linarith) he hs hd
      (by unfold δ; linarith) hv hw))


#print axioms sparse_exponents
end Korselt.Almost
