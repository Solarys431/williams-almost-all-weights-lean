module

public import MixingTransfer
public import FiniteCRT

@[expose] public section
noncomputable section
namespace Korselt.Almost
open Finset Filter Real
open scoped Classical
set_option autoImplicit false

theorem distinct_reps (A : Finset ℕ) (R : ℕ → ℕ → Prop)
    (h : ∀ a ∈ A, ∃ T : Finset ℕ, A.card ≤ T.card ∧ ∀ q ∈ T, R a q) :
    ∃ Q : ℕ → ℕ, Set.InjOn Q (↑A : Set ℕ) ∧ ∀ a ∈ A, R a (Q a) := by
  induction A using Finset.induction_on with
  | empty => exact ⟨id,by simp,by simp⟩
  | @insert a A ha ih =>
    obtain ⟨Q,hQ,hR⟩ := ih (fun i hi => by
      obtain ⟨T,ht,hg⟩ := h i (mem_insert_of_mem hi)
      exact ⟨T,(card_le_card (subset_insert _ _)).trans ht,hg⟩)
    obtain ⟨T,hT,hg⟩ := h a (mem_insert_self _ _)
    rw [card_insert_of_notMem ha] at hT
    obtain ⟨q,hq,hn⟩ := exists_mem_notMem_of_card_lt_card
      (show (A.image Q).card < T.card from lt_of_le_of_lt card_image_le hT)
    let Q' (x : ℕ) := if x = a then q else Q x
    have H (i : ℕ) (hi : i ∈ A) : Q' i = Q i :=
      ite_eq_right (by rintro rfl; exact ha hi)
    have hq' : Q' a = q := by simp [Q']
    have hne (i : ℕ) (hi : i ∈ A) : q ≠ Q i := by
      intro e
      exact hn (mem_image.mpr ⟨i,hi,e.symm⟩)
    refine ⟨Q',?_,?_⟩
    · intro i hi0 j hj0 e
      rcases mem_insert.mp hi0 with rfl | hi
      · rcases mem_insert.mp hj0 with rfl | hj
        · rfl
        · rw [hq',H j hj] at e
          exact (hne _ hj e).elim
      · rcases mem_insert.mp hj0 with rfl | hj
        · rw [hq',H i hi] at e
          exact (hne _ hi e.symm).elim
        · exact hQ hi hj ((H i hi).symm.trans (e.trans (H j hj)))
    · intro i hi
      rcases mem_insert.mp hi with rfl|hi
      · rw [hq']; exact hg _ hq
      · rw [H _ hi]; exact hR _ hi

def Options (z : ℕ → ℝ) (c τ η θ C : ℝ) : Prop :=
  ∀ᶠ X : ℕ in atTop, ∀ a ∈ Icc 1 (scale τ X),
    Eligible (scale τ X) a (z (scale τ X)) (c * scale τ X) →
      ∃ T : Finset ℕ, scale τ X ≤ T.card ∧ ∀ q ∈ T,
        Nonempty (Mixing (scale τ X) a q X τ η
          (C * (scale τ X : ℝ)^θ * log (scale τ X)))

theorem mix_of_options {z : ℕ → ℝ} {c τ η θ C : ℝ} (h : Options z c τ η θ C) :
    MixingSupply z c τ η θ C := by
  filter_upwards [h] with X hx
  refine distinct_reps (Icc 1 (scale τ X)) (fun a q =>
    Eligible (scale τ X) a (z (scale τ X)) (c * scale τ X) →
    Nonempty (Mixing (scale τ X) a q X τ η
      (C * (scale τ X : ℝ)^θ * log (scale τ X)))) ?_
  intro a ha
  by_cases he : Eligible (scale τ X) a (z (scale τ X)) (c * scale τ X)
  · obtain ⟨T,ht,hT⟩ := hx a ha he
    exact ⟨T,by simpa using ht,fun q hq _ => hT q hq⟩
  · exact ⟨Icc 1 (scale τ X),le_rfl,fun _ _ h' => (he h').elim⟩

#print axioms distinct_reps
#print axioms mix_of_options
end Korselt.Almost
