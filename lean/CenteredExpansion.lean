module

public import WindowSum

@[expose] public section
noncomputable section
namespace Korselt.Almost
open Finset
open scoped Classical
set_option autoImplicit false
namespace Window


def mixed (l n : ℕ) (f : ℕ → ℝ) (s : Finset V) :=
  ∑ p ∈ window l n, ∏ i ∈ s, f (points p i).toNat

def coefficient (r : ℝ) (s : Finset V) :=
  ∏ _i ∈ (univ : Finset V) \ s, -r

theorem expand (l n : ℕ) (f : ℕ → ℝ) (r : ℝ) :
    raw l n (fun x => f x - r) =
      ∑ s ∈ (univ : Finset V).powerset, mixed l n f s * coefficient r s := by
  unfold raw mixed coefficient
  simp_rw [sub_eq_add_neg,prod_add, sum_mul]
  rw [sum_comm]

theorem cancel_main (r K : ℝ) :
    (∑ s ∈ (univ : Finset V).powerset, (K * r^s.card) * coefficient r s) = 0 := by
  simp_rw [mul_assoc, ← mul_sum]
  have h := prod_add (fun _ : V => r) (fun _ : V => -r) univ
  simp only [prod_const] at h
  simp only [coefficient,prod_const,← h,add_neg_cancel]
  have hn : (univ : Finset V).card ≠ 0 := by decide
  rw [zero_pow hn,mul_zero]

theorem only_error (l n : ℕ) (f : ℕ → ℝ) (r K : ℝ) :
    raw l n (fun x => f x - r) =
      ∑ s ∈ (univ : Finset V).powerset, (mixed l n f s - K*r^s.card) * coefficient r s := by
  simp_rw [sub_mul,sum_sub_distrib,cancel_main,sub_zero]
  exact expand l n f r

theorem mix_empty (l n : ℕ) (f : ℕ → ℝ) :
    mixed l n f ∅ = ((window l n).card:ℝ) := by simp [mixed]

theorem center_bound {l n : ℕ} (f : ℕ → ℝ) {r K δ : ℝ} (hr : |r| ≤ 1) (hd : 0 ≤ δ)
    (h : ∀ s : Finset V, |mixed l n f s - K*r^s.card| ≤ δ) :
    |raw l n (fun x => f x - r)| ≤ 256 * δ := by
  rw [only_error l n f r K]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hc : ((univ : Finset V).powerset).card = 256 := by
    rw [card_powerset, card_univ]
    decide
  have hp (s : Finset V) : |coefficient r s| ≤ 1 := by
    unfold coefficient
    rw [prod_const,abs_pow,abs_neg]
    exact pow_le_one₀ (abs_nonneg _) hr
  calc
    _ ≤ ∑ _s ∈ (univ : Finset V).powerset, δ :=
      sum_le_sum fun s _ => by
        rw [abs_mul]
        exact (mul_le_mul (h s) (hp s) (abs_nonneg _) hd).trans_eq (mul_one _)
    _ = _ := by rw [sum_const,hc,nsmul_eq_mul]; norm_num
#print axioms center_bound
end Window
end Korselt.Almost
