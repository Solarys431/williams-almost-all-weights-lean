module

public import Sparse
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! Spectral damping and a finite lower bound on the number of good subsets. -/
set_option autoImplicit false
noncomputable section
namespace Korselt.Selection
open Finset

theorem single_damping (u : ℝ) (z : ℂ) (hz : ‖z‖ = 1) :
    ‖(u : ℂ) * z + (1 - (u : ℂ))‖ ≤ Real.exp (-(u * (1-u) * (1-z.re))) := by
  have hunit : z.re * z.re + z.im * z.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hz, one_pow]
  have hid : ‖(u : ℂ) * z + (1 - (u : ℂ))‖ ^ 2 =
      1 - 2 * (u * (1-u) * (1-z.re)) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.one_re, Complex.one_im, zero_mul, sub_zero, add_zero]
    linear_combination u^2 * hunit
  apply le_of_sq_le_sq _ (Real.exp_pos _).le
  rw [hid, sq, ← Real.exp_add]
  linarith [Real.add_one_le_exp (-(u * (1-u) * (1-z.re)) + -(u * (1-u) * (1-z.re)))]

variable {ι G : Type*} [Fintype ι] [AddCommGroup G] [Fintype G]

def amplitude (r : ι → ℝ) (g : ι → G) (ψ : AddChar G ℂ) : ℝ :=
  ∏ i, ‖(r i : ℂ) * ψ (g i) + (1 - (r i : ℂ))‖

def loss (r : ι → ℝ) (g : ι → G) (ψ : AddChar G ℂ) : ℝ :=
  ∑ i, r i * (1-r i) * (1-(ψ (g i)).re)

theorem damping (r : ι → ℝ) (g : ι → G) (ψ : AddChar G ℂ) :
    amplitude r g ψ ≤ Real.exp (- loss r g ψ) := by
  unfold amplitude loss
  rw [← sum_neg_distrib, Real.exp_sum]
  exact prod_le_prod₀ (fun _ _ => norm_nonneg _)
    (fun i _ => single_damping (r i) (ψ (g i)) (ψ.norm_apply _))

theorem error_split (r : ι → ℝ) (g : ι → G) (E : Finset (AddChar G ℂ))
    (d : ℝ) (hd : ∀ ψ : AddChar G ℂ, ψ ≠ 0 → ψ ∉ E → d ≤ loss r g ψ) :
    error r g ≤ (∑ ψ ∈ E, amplitude r g ψ) + (Fintype.card G : ℝ) * Real.exp (-d) := by
  classical
  let T := (univ : Finset (AddChar G ℂ)).erase 0
  change (∑ ψ ∈ T, amplitude r g ψ) ≤ _
  rw [← sum_filter_add_sum_filter_not T (fun ψ => ψ ∈ E)]
  refine add_le_add (sum_le_sum_of_subset_of_nonneg
    (fun ψ h => (mem_filter.mp h).2) (fun ψ _ _ => prod_nonneg fun _ _ => norm_nonneg _)) ?_
  calc
    _ ≤ ∑ _ψ ∈ T with _ψ ∉ E, Real.exp (-d) := sum_le_sum fun ψ h =>
      (damping r g ψ).trans (Real.exp_le_exp.mpr (neg_le_neg
        (hd ψ (mem_erase.mp (mem_filter.mp h).1).1 (mem_filter.mp h).2)))
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      exact_mod_cast (card_le_univ (T.filter fun ψ => ψ ∉ E)).trans_eq AddChar.card_eq


variable [DecidableEq ι] [DecidableEq G]

/-- Force more than m different positive-mass subsets hitting w.
Unlike a bare equidistribution assumption, the hypotheses are a lower bound
on ordinary losses and a bound for the exceptional part only. -/
theorem more_than {r : ι → ℝ} (hr : ∀ i, r i ∈ Set.Icc (0:ℝ) 1)
    (g : ι → G) (w : G) (J : Finset ι) (l u m : ℕ) {ρ x y : ℝ}
    (hρ : ρ ∈ Set.Icc (0:ℝ) 1) (hj : ∀ i ∈ J, r i ≤ ρ)
    (hx : 0 < x) (hx1 : x ≤ 1) (hy : 1 ≤ y)
    (E : Finset (AddChar G ℂ)) (d : ℝ)
    (hd : ∀ ψ : AddChar G ℂ, ψ ≠ 0 → ψ ∉ E → d ≤ loss r g ψ)
    (budget : (∑ ψ ∈ E, amplitude r g ψ) + (Fintype.card G : ℝ) * Real.exp (-d) +
      (Fintype.card G : ℝ) * (gen r J x / x ^ (l - 1) + gen r J y / y ^ (u + 1) +
        (m : ℝ) * ρ ^ l) < 1) :
    m < (choices r g w J l u).card := by
  by_contra! hsmall
  have hc : ((choices r g w J l u).card : ℝ) ≤ m := by exact_mod_cast hsmall
  have hterm := mul_le_mul_of_nonneg_right hc (pow_nonneg hρ.1 l)
  have he := error_split r g E d hd
  have ht := sparse_count hr g w J l u hρ hj hx hx1 hy
  linarith [mul_le_mul_of_nonneg_left hterm (Nat.cast_nonneg (α := ℝ) (Fintype.card G))]

#print axioms more_than
#print axioms single_damping
#print axioms damping
#print axioms error_split
end Korselt.Selection
