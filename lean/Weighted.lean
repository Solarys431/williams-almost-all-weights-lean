module

public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Independent Bernoulli subset selection, extending the unweighted
argument of Falsario.Conteggio. No prime-distribution assumptions. -/
set_option autoImplicit false
noncomputable section
namespace Korselt.Selection
open Finset
variable {ι G : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup G]

/-- Probability of the exact subset, including all rejected coordinates. -/
def mass (r : ι → ℝ) (s : Finset ι) : ℝ :=
  (∏ i ∈ s, r i) * ∏ i ∈ sᶜ, (1 - r i)

theorem mass_nonneg {r : ι → ℝ} (hr : ∀ i, r i ∈ Set.Icc (0:ℝ) 1) (s : Finset ι) :
    0 ≤ mass r s :=
  mul_nonneg (prod_nonneg fun i _ => (hr i).1)
    (prod_nonneg fun i _ => sub_nonneg.mpr (hr i).2)

theorem mass_total (r : ι → ℝ) : ∑ s : Finset ι, mass r s = 1 := by
  unfold mass
  rw [← Fintype.prod_add r (fun i => 1 - r i)]
  simp

/-- An item assigned probability one occurs in every positive-mass subset. -/
theorem mandatory {r : ι → ℝ} {s : Finset ι} (hs : 0 < mass r s)
    {i : ι} (hi : r i = 1) : i ∈ s := by
  by_contra hn
  have he : ∏ j ∈ sᶜ, (1 - r j) = 0 :=
    prod_eq_zero (mem_compl.mpr hn) (by simp [hi])
  simp [mass, he] at hs

/-- Weighted product expanded on subsets before applying orthogonality. -/
theorem expand (r : ι → ℝ) (g : ι → G) (w : G) (ψ : AddChar G ℂ) :
    ψ (-w) * ∏ i, ((r i : ℂ) * ψ (g i) + (1 - (r i : ℂ))) =
      ∑ s : Finset ι, (mass r s : ℂ) * ψ (∑ i ∈ s, g i - w) := by
  rw [Fintype.prod_add (fun i => (r i : ℂ) * ψ (g i)) (fun i => 1 - (r i : ℂ)), mul_sum]
  refine sum_congr rfl fun s _ => ?_
  have h : ψ (∑ i ∈ s, g i) = ∏ i ∈ s, ψ (g i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => rw [sum_insert hi, prod_insert hi, AddChar.map_add_eq_mul, ih (mem_univ s)]
  rw [prod_mul_distrib, sub_eq_add_neg, AddChar.map_add_eq_mul, h]
  simp only [mass, Complex.ofReal_mul, Complex.ofReal_prod, Complex.ofReal_sub, Complex.ofReal_one]
  ring

variable [Fintype G] [DecidableEq G]

def hits (g : ι → G) (w : G) : Finset (Finset ι) :=
  univ.filter (fun s => ∑ i ∈ s, g i = w)

theorem weighted_fourier (r : ι → ℝ) (g : ι → G) (w : G) :
    (Fintype.card G : ℂ) * ↑(∑ s ∈ hits g w, mass r s) =
      ∑ ψ : AddChar G ℂ, ψ (-w) * ∏ i, ((r i : ℂ) * ψ (g i) + (1 - (r i : ℂ))) := by
  simp_rw [expand]
  rw [sum_comm]
  simp_rw [← mul_sum, AddChar.sum_apply_eq_ite, sub_eq_zero]
  simp [hits, Complex.ofReal_sum, ← sum_filter, mul_comm]
  rw [mul_sum]


/-- Error budget independent of the target. -/
def error (r : ι → ℝ) (g : ι → G) : ℝ :=
  ∑ ψ ∈ (univ : Finset (AddChar G ℂ)).erase 0,
    ∏ i, ‖(r i : ℂ) * ψ (g i) + (1 - (r i : ℂ))‖

theorem hit_lower (r : ι → ℝ) (g : ι → G) (w : G) :
    1 - error r g ≤ (Fintype.card G : ℝ) * ∑ s ∈ hits g w, mass r s := by
  have h := weighted_fourier r g w
  rw [← add_sum_erase _ _ (mem_univ (0 : AddChar G ℂ))] at h
  have h0 : (0 : AddChar G ℂ) (-w) *
      ∏ i, ((r i : ℂ) * (0 : AddChar G ℂ) (g i) + (1 - (r i : ℂ))) = 1 := by
    simp
  rw [h0] at h
  have e := congrArg Complex.re h
  simp only [Complex.add_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.one_re,
    Complex.re_sum] at e
  rw [e, sub_eq_add_neg, add_le_add_iff_left]
  unfold error
  rw [← sum_neg_distrib]
  refine sum_le_sum fun ψ _ => ?_
  have hψ := (abs_le.mp (Complex.abs_re_le_norm (ψ (-w) *
    ∏ i, ((r i : ℂ) * ψ (g i) + (1 - (r i : ℂ)))))).1
  rw [norm_mul, ψ.norm_apply, one_mul, norm_prod, Complex.mul_re] at hψ
  exact hψ

#print axioms mass_total
#print axioms mandatory
#print axioms weighted_fourier
#print axioms hit_lower
end Korselt.Selection
