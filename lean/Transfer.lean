module

public import Draw

@[expose] public section

/-! Composition of first and second moments with the finite selection step.
The assumptions below are inputs, not declarations of the analytic theorems. -/
namespace Korselt.Almost
open Finset
noncomputable section
open scoped Classical
set_option autoImplicit false

def Band (Y a : ℕ) (n : ℕ) := 2*Y < n ∧ n ≤ 3*Y ∧ a < n

def supply (Y a : ℕ) (z : ℝ) :=
  ((Ioc (2*Y) (3*Y)).filter Nat.Prime).filter fun p =>
    ∀ q ∈ ((p-a)*(p+a)).primeFactors, (q:ℝ) ≤ z

def logMass (Y a : ℕ) (z : ℝ) : ℝ :=
  ∑ p ∈ supply Y a z, Real.log p

def Eligible (Y a : ℕ) (z m : ℝ) : Prop :=
  m / ((2 : ℕ) : ℝ) ≤ ((supply Y a z).card:ℝ)*Real.log (3*Y:ℕ)

theorem mass_to_supply {Y a : ℕ} {z m : ℝ} (h : m/2 ≤ logMass Y a z) :
    Eligible Y a z m := by
  have he : logMass Y a z ≤ (supply Y a z).card • Real.log (3*Y:ℕ) := by
    refine sum_le_card_nsmul _ _ _ ?_
    intro p hp
    obtain ⟨hi,hp'⟩ := mem_filter.mp (mem_filter.mp hp).1
    exact Real.log_le_log (by exact_mod_cast hp'.pos)
      (by exact_mod_cast (mem_Ioc.mp hi).2)
  rw [nsmul_eq_mul] at he
  exact h.trans he

/-- All but a bounded exceptional set have disjoint families of bounded
products. The Draw instances are required only on eligible fibres. -/
theorem finite_transfer {Y l u X : ℕ} {z m v w b E target : ℝ}
    (hm : 0 < m) (B : ℕ → ℝ)
    (h1 : ((Icc 1 Y).card:ℝ) * m - b ≤ ∑ a ∈ Icc 1 Y, B a)
    (h2 : ∑ a ∈ Icc 1 Y, B a ^ 2 ≤ ((Icc 1 Y).card:ℝ) * m ^ 2 + v)
    (h3 : ∑ a ∈ Icc 1 Y, |logMass Y a z - B a| ≤ w)
    (hbudget : 4*m*w + 16*(v+2*m*b) ≤ E*m^2)
    (Q : ℕ → ℕ) (hin : Set.InjOn Q (↑(Icc 1 Y) : Set ℕ))
    (hd : ∀ a ∈ Icc 1 Y, Eligible Y a z m → Nonempty (Draw Y a (Q a) X l u target)) :
    ∃ (G : Finset ℕ) (V : ℕ → Finset ℕ), G ⊆ Icc 1 Y ∧
      (((Icc 1 Y) \ G).card : ℝ) ≤ E ∧
      ((↑G : Set ℕ).PairwiseDisjoint V) ∧
      ∀ a ∈ G, target ≤ (V a).card ∧ ∀ n ∈ V a, Capped Y a (Q a) X l u n := by
  classical
  let A (a : ℕ) := logMass Y a z
  let bad := (Icc 1 Y).filter (fun a => A a < m/2)
  have he : (bad.card : ℝ) ≤ E := by
    apply le_of_mul_le_mul_right _ (pow_pos hm 2)
    exact (exceptional_bound (Icc 1 Y) A B hm h1 h2 h3).trans hbudget
  let G := Icc 1 Y \ bad
  have sub : G ⊆ Icc 1 Y := sdiff_subset
  have hall (a : ℕ) : ∃ V : Finset ℕ, a ∈ G →
      target ≤ V.card ∧ ∀ n ∈ V, Capped Y a (Q a) X l u n := by
    by_cases ha : a ∈ G
    · have hnot := (mem_sdiff.mp ha).2
      have hh : m/2 ≤ A a := le_of_not_gt fun hlt => hnot (mem_filter.mpr ⟨sub ha,hlt⟩)
      obtain ⟨D⟩ := hd a (sub ha) (mass_to_supply hh)
      obtain ⟨V,hV⟩ := D.count
      exact ⟨V,fun _ => hV⟩
    · exact ⟨∅,fun h => False.elim (ha h)⟩
  choose V hV using hall
  refine ⟨G,V,sub,?_,?_,hV⟩
  · have hb : (Icc 1 Y \ G) ⊆ bad := by
      intro a ha
      obtain ⟨hi,hh⟩ := mem_sdiff.mp ha
      exact Classical.byContradiction fun hn => hh (mem_sdiff.mpr ⟨hi,hn⟩)
    exact (Nat.cast_le.mpr (card_le_card hb)).trans he
  · intro a ha a' ha' hne
    refine disjoint_left.mpr fun {n} hn hn' => ?_
    exact hne (hin (sub ha) (sub ha') (big_unique ((hV a ha).2 n hn) ((hV a' ha').2 n hn')))

#print axioms finite_transfer
#check @finite_transfer
end
end Korselt.Almost
