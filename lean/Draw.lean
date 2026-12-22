module

public import CountProducts
public import Moments

@[expose] public section

/-! Quantitative transfer from a fixed scale. The moment, mixing and
height estimates are inputs. This does not assume the size of any fibre. -/
namespace Korselt.Almost
open Finset
noncomputable section
set_option autoImplicit false

theorem atoms {ι : Type*} (A : Finset ι) (wt : ι → ℝ)
    {success atom target : ℝ} (h : success ≤ ∑ s ∈ A, wt s)
    (hu : ∀ s ∈ A, wt s ≤ atom) (hp : 0 < atom) (ht : target * atom ≤ success) :
    target ≤ A.card := by
  apply (mul_le_mul_iff_left₀ hp).mp
  have hh := sum_le_card_nsmul A wt atom hu
  rw [nsmul_eq_mul] at hh
  exact ht.trans (h.trans hh)

structure Draw (Y a q X l u : ℕ) (target : ℝ) where
  primes : Finset ℕ
  pool : Pool Y a q primes
  height : q * (3*Y)^u ≤ X
  choices : Finset (Finset ℕ)
  wt : Finset ℕ → ℝ
  support : ∀ s ∈ choices, s ⊆ primes
  nonneg : ∀ s ∈ choices, 0 ≤ wt s
  atom : ℝ
  pos : 0 < atom
  cap : ∀ s ∈ choices, l ≤ s.card → s.card ≤ u → wt s ≤ atom
  first : 0 < l
  mass : ℝ
  loss : ℝ
  mix : mass ≤ ∑ s ∈ choices, if Even s.card ∧ modulus q a ∣ ((∏ p ∈ s, p : ℕ) : ℤ) - 1
      then wt s else 0
  tail : (∑ s ∈ choices, if s.card < l ∨ u < s.card then wt s else 0) ≤ loss
  budget : target * atom + loss ≤ mass

theorem Draw.count {Y a q X l u : ℕ} {target : ℝ} (D : Draw Y a q X l u target) :
    ∃ V : Finset ℕ, target ≤ V.card ∧ ∀ n ∈ V, Capped Y a q X l u n := by
  classical
  let A := D.choices.filter fun s => Hit a q s ∧ l ≤ s.card ∧ s.card ≤ u
  have hp (s) (hs : s ∈ A) := (mem_filter.mp hs).2
  obtain ⟨V,hcard,hV⟩ := D.pool.family A (fun s hs =>
    ⟨D.support s (mem_filter.mp hs).1,hp s hs⟩) D.height
  refine ⟨V,?_,hV⟩
  rw [hcard]
  refine atoms A D.wt (success := D.mass-D.loss) ?_ (fun s hs =>
    D.cap s (mem_filter.mp hs).1 (hp s hs).2.1 (hp s hs).2.2) D.pos (le_sub_iff_add_le.mpr D.budget)
  · unfold A
    rw [sum_filter,sub_le_iff_le_add]
    refine D.mix.trans ?_
    refine le_trans ?_ (add_le_add le_rfl D.tail)
    rw [← sum_add_distrib]
    refine sum_le_sum fun s hs => ?_
    have hn := D.nonneg s hs
    by_cases hw : s.card < l ∨ u < s.card
    · rw [ite_eq_left hw]
      split_ifs <;> linarith
    have hl : l ≤ s.card := by omega
    have hu : s.card ≤ u := by omega
    have ne : s.Nonempty := card_pos.mp (D.first.trans_le hl)
    simp only [Hit,ne,hl,hu,true_and, and_true, ite_eq_right hw,add_zero]
    split_ifs <;> exact le_rfl

#print axioms Draw.count
end
end Korselt.Almost
