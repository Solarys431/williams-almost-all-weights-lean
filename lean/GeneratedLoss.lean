module

public import Generated
public import MixingData

@[expose] public section
noncomputable section
namespace Korselt.Almost
open Sottogruppi Finset Real Korselt.Selection
open scoped Classical
set_option autoImplicit false
variable {m : ℕ} [NeZero m]

def enumT (T : Finset ℕ) : Fin T.card ≃ ↥T :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe T)).symm

def labelsT (m : ℕ) (T : Finset ℕ) (i : Fin T.card) :=
  generatedAt m T (enumT T i)

theorem loss_generators (T : Finset ℕ) (ψ : AddChar (subgroupAt m T) ℂ) (hne : ψ ≠ 0)
    {d p : ℝ} (hd : 0 ≤ d) (hp : 0 < p) (hhalf : p ≤ 1/2)
    (ht : ∀ χ, χ ∉ ann (phaseMap m) T → d * T.card < Sottogruppi.dist (phaseMap m) T χ) :
    4 * (T.card*p) * d^2 ≤ loss (fun _ => p) (labelsT m T) ψ := by
  obtain ⟨χ,hχ,he⟩ := nontrivial_lift ψ hne
  have hh := sum_loss T χ hd (ht χ hχ)
  have heq : ∑ i, (1 - (ψ (labelsT m T i)).re) =
      ∑ j ∈ T, (1 - (χ (labelAt m j)).re) := by
    rw [← sum_coe_sort T (fun j => 1 - (χ (labelAt m j)).re)]
    refine Fintype.sum_equiv (enumT T) _ _ ?_
    intro i
    rw [he]
    rfl
  rw [loss,←mul_sum,heq]
  apply le_trans _ (mul_le_mul_of_nonneg_left hh (mul_nonneg hp.le (by linarith)))
  have ht0 : 0 ≤ (T.card:ℝ) * p * d^2 := by positivity
  linarith only [mul_nonneg (show 0 ≤ 1/2 - p by linarith) ht0]

#print axioms loss_generators
end Korselt.Almost
