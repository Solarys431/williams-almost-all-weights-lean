module

public import Weighted

@[expose] public section

/-! Generating functions, two-sided exponential tails, and a counting theorem
for Bernoulli subsets in a finite abelian group. -/
set_option autoImplicit false
noncomputable section
namespace Korselt.Selection
open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def gen (r : ι → ℝ) (J : Finset ι) (z : ℝ) : ℝ :=
  ∏ i ∈ J, (r i * z + (1 - r i))

theorem moment (r : ι → ℝ) (J : Finset ι) (z : ℝ) :
    ∑ s : Finset ι, mass r s * z ^ (s ∩ J).card = gen r J z := by
  let f := fun i => r i * (if i ∈ J then z else 1)
  have he : gen r J z = ∏ i, (f i + (1 - r i)) := by
    rw [← prod_subset (subset_univ J) (f := fun i => f i + (1 - r i))
      (fun i _ hi => by simp [f, hi])]
    exact prod_congr rfl fun i hi => by simp [f, hi]
  rw [he, Fintype.prod_add f (fun i => 1 - r i)]
  refine sum_congr rfl fun s _ => ?_
  unfold f mass
  rw [prod_mul_distrib, ← prod_filter, filter_mem_eq_inter, prod_const]
  ring

theorem atom_bound {r : ι → ℝ} (hr : ∀ i, r i ∈ Set.Icc (0:ℝ) 1)
    {J : Finset ι} {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0:ℝ) 1) (hj : ∀ i ∈ J, r i ≤ ρ)
    (s : Finset ι) {l : ℕ} (hl : l ≤ (s ∩ J).card) : mass r s ≤ ρ ^ l := by
  calc
    mass r s ≤ ∏ i ∈ s, r i := mul_le_of_le_one_right
      (prod_nonneg fun i _ => (hr i).1)
      (prod_le_one₀ (fun i _ => sub_nonneg.mpr (hr i).2)
        (fun i _ => sub_le_self _ (hr i).1))
    _ ≤ ∏ i ∈ s ∩ J, r i := prod_le_prod_of_subset_of_le_one₀ inter_subset_left
      (fun i _ => (hr i).1) (fun i _ _ => (hr i).2)
    _ ≤ ∏ _i ∈ s ∩ J, ρ := prod_le_prod₀ (fun i _ => (hr i).1)
      (fun i hi => hj i (mem_inter.mp hi).2)
    _ ≤ ρ ^ l := by rw [prod_const]; exact pow_le_pow_of_le_one hρ.1 hρ.2 hl

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Restrict to realizable selections, including every mandatory coordinate. -/
def choices (r : ι → ℝ) (g : ι → G) (w : G) (J : Finset ι) (l u : ℕ) :
    Finset (Finset ι) :=
  (hits g w).filter fun s => 0 < mass r s ∧ l ≤ (s ∩ J).card ∧ (s ∩ J).card ≤ u

theorem upper_mass {r : ι → ℝ} (hr : ∀ i, r i ∈ Set.Icc (0:ℝ) 1)
    (g : ι → G) (w : G) (J : Finset ι) (l u : ℕ) {ρ x y : ℝ}
    (hρ : ρ ∈ Set.Icc (0:ℝ) 1) (hj : ∀ i ∈ J, r i ≤ ρ)
    (hx : 0 < x) (hx1 : x ≤ 1) (hy : 1 ≤ y) :
    ∑ s ∈ hits g w, mass r s ≤
      gen r J x / x ^ (l - 1) + gen r J y / y ^ (u + 1) +
        ((choices r g w J l u).card : ℝ) * ρ ^ l := by
  classical
  have hy0 : 0 < y := lt_of_lt_of_le zero_lt_one hy
  let L := fun s : Finset ι => mass r s * x ^ (s ∩ J).card / x ^ (l - 1)
  let U := fun s : Finset ι => mass r s * y ^ (s ∩ J).card / y ^ (u + 1)
  let I := fun s : Finset ι => if s ∈ choices r g w J l u then ρ ^ l else 0
  have LS : ∑ s, L s = gen r J x / x ^ (l - 1) := by
    unfold L
    rw [← sum_div, moment]
  have US : ∑ s, U s = gen r J y / y ^ (u + 1) := by
    unfold U
    rw [← sum_div, moment]
  have IS : ∑ s, I s = ((choices r g w J l u).card : ℝ) * ρ ^ l := by
    unfold I
    rw [← sum_filter]
    simp
  rw [← LS, ← US, ← IS, ← sum_add_distrib, ← sum_add_distrib]
  calc
    _ ≤ ∑ s ∈ hits g w, (L s + U s + I s) := by
      refine sum_le_sum fun s hs => ?_
      have hm := mass_nonneg hr s
      have hL : 0 ≤ L s := div_nonneg (mul_nonneg hm (pow_nonneg hx.le _)) (pow_nonneg hx.le _)
      have hU : 0 ≤ U s := div_nonneg (mul_nonneg hm (pow_nonneg hy0.le _)) (pow_nonneg hy0.le _)
      have hI : 0 ≤ I s := by unfold I; split; exact pow_nonneg hρ.1 _; exact le_rfl
      by_cases hl : l ≤ (s ∩ J).card
      · by_cases hu : (s ∩ J).card ≤ u
        · rcases hm.eq_or_lt with h | h
          · linarith
          · have hI' : I s = ρ ^ l := ite_eq_left (mem_filter.mpr ⟨hs,h,hl,hu⟩)
            linarith [atom_bound hr hρ hj s hl]
        · have hb : mass r s ≤ U s := (le_div_iff₀ (pow_pos hy0 _)).mpr
            (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hy (by omega)) hm)
          linarith
      · have hb : mass r s ≤ L s := (le_div_iff₀ (pow_pos hx _)).mpr
          (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hx.le hx1 (by omega)) hm)
        linarith
    _ ≤ _ := by
      refine sum_le_sum_of_subset_of_nonneg (subset_univ _) ?_
      intro s _ _
      have hm := mass_nonneg hr s
      have hI : 0 ≤ I s := by unfold I; split; exact pow_nonneg hρ.1 _; exact le_rfl
      exact add_nonneg (add_nonneg
        (div_nonneg (mul_nonneg hm (pow_nonneg hx.le _)) (pow_nonneg hx.le _))
        (div_nonneg (mul_nonneg hm (pow_nonneg hy0.le _)) (pow_nonneg hy0.le _))) hI


variable [Fintype G]

/-- Finite analogue of sparse selection with arbitrary mandatory and optional entries.
The left-hand unit is the trivial character. The other contributions are the
Fourier error, two size tails, and the number of admissible choices times an atom cap. -/
theorem sparse_count {r : ι → ℝ} (hr : ∀ i, r i ∈ Set.Icc (0:ℝ) 1)
    (g : ι → G) (w : G) (J : Finset ι) (l u : ℕ) {ρ x y : ℝ}
    (hρ : ρ ∈ Set.Icc (0:ℝ) 1) (hj : ∀ i ∈ J, r i ≤ ρ)
    (hx : 0 < x) (hx1 : x ≤ 1) (hy : 1 ≤ y) :
    1 ≤ error r g + (Fintype.card G : ℝ) *
      (gen r J x / x ^ (l - 1) + gen r J y / y ^ (u + 1) +
        ((choices r g w J l u).card : ℝ) * ρ ^ l) := by
  have hn := mul_le_mul_of_nonneg_left (upper_mass hr g w J l u hρ hj hx hx1 hy)
    (Nat.cast_nonneg (α := ℝ) (Fintype.card G))
  linarith [hit_lower r g w]

#print axioms upper_mass
#print axioms sparse_count
end Korselt.Selection
