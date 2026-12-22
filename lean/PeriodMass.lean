module

public import LocalMoments

@[expose] public section
noncomputable section
namespace Korselt.Almost
open Finset
open scoped Classical
set_option autoImplicit false

open Filter Real

theorem norm_pos (w : ℕ) : 0 < normalizer w := by
  have hw := wheel_pos w
  have hh := Nat.totient_pos.mpr hw
  unfold normalizer
  positivity

theorem rw_bounds (w n : ℕ) : 0 ≤ rWeight w n ∧ rWeight w n ≤ normalizer w := by
  change 0 ≤ (if n.Coprime (wheel w) then normalizer w else 0) ∧
    (if n.Coprime (wheel w) then normalizer w else 0) ≤ normalizer w
  split <;> simp [le_of_lt (norm_pos w)]

theorem full_period (w : ℕ) :
    ∑ i ∈ range (wheel w), rWeight w i = (wheel w:ℝ) := by
  change ∑ i ∈ range (wheel w), (if i.Coprime (wheel w) then normalizer w else 0) = _
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  exact normalization w

theorem rw_period (w i : ℕ) : rWeight w (wheel w + i) = rWeight w i := by
  change (if (wheel w+i).Coprime (wheel w) then normalizer w else 0) =
    (if i.Coprime (wheel w) then normalizer w else 0)
  have H : (wheel w+i).Coprime (wheel w) ↔ i.Coprime (wheel w) := by
    rw [Nat.coprime_iff_gcd_eq_one, Nat.coprime_iff_gcd_eq_one,
      Nat.gcd_comm (wheel w+i), Nat.add_comm (wheel w) i, Nat.gcd_add_self_right, Nat.gcd_comm]
  simp only [H]

theorem total_blocks (w k : ℕ) :
    ∑ i ∈ range (wheel w * k), rWeight w i = ((wheel w * k:ℕ):ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, Nat.add_comm, sum_range_add, full_period]
    simp_rw [rw_period,ih,Nat.cast_add]

theorem period_budget (w N : ℕ) :
    (N:ℝ) - wheel w ≤ ∑ i ∈ range N, rWeight w i ∧
    ∑ i ∈ range N, rWeight w i ≤ (N:ℝ) + wheel w := by
  have hh (A B : ℕ) (h : A ≤ B) :
      ∑ i ∈ range A, rWeight w i ≤ ∑ i ∈ range B, rWeight w i :=
    sum_le_sum_of_subset_of_nonneg (range_mono h) (fun i _ _ => (rw_bounds w i).1)
  have hlo := Nat.mul_div_le N (wheel w)
  have hhi := Nat.mod_lt N (wheel_pos w)
  have he := Nat.mod_add_div N (wheel w)
  have h1 := hh _ _ hlo
  have h2 := hh N (wheel w * (N / wheel w + 1)) (by rw [Nat.mul_succ]; omega)
  rw [total_blocks] at h1 h2
  refine ⟨le_trans ?_ h1,le_trans h2 ?_⟩
  · rw [sub_le_iff_le_add]
    exact_mod_cast (show N ≤ wheel w * (N / wheel w) + wheel w by omega)
  · exact_mod_cast (show wheel w * (N / wheel w + 1) ≤ N + wheel w by rw [Nat.mul_succ]; omega)

theorem mass_band (w Y : ℕ) (hy : 4 * wheel w ≤ Y) :
    (Y:ℝ)/2 ≤ ∑ m ∈ Ioc (2*Y) (3*Y), rWeight w m := by
  have he : range (3*Y+1) = range (2*Y+1) ∪ Ioc (2*Y) (3*Y) := by
    ext x; simp; omega
  have hd : Disjoint (range (2*Y+1)) (Ioc (2*Y) (3*Y)) := by
    rw [Finset.disjoint_left]; intro x hx hh
    simp at hx hh; omega
  have a := (period_budget w (3*Y+1)).1
  have b := (period_budget w (2*Y+1)).2
  rw [he,sum_union hd] at a
  push_cast at a b
  linarith [show (4:ℝ)*wheel w ≤ Y by exact_mod_cast hy]

#print axioms mass_band
#print axioms period_budget
end Korselt.Almost
