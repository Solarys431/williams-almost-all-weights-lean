module

public import ClassLawGRH
public import IncrociParita

@[expose] public section
namespace Korselt.Almost
open Finset Filter Real
noncomputable section
set_option autoImplicit false

def wide (Y : ℕ) := (Icc 1 (6*Y)).filter Nat.Prime
def logW (Y p : ℕ) := log p * log (((6*Y:ℕ):ℝ) / p) / log 2

theorem wide_terms {Y : ℕ} (hy : 2 ≤ Y) :
    (∀ p ∈ wide Y, 0 ≤ logW Y p) ∧
    (∀ p ∈ Ioc (2*Y) (3*Y), 1 ≤ logW Y p) ∧
    ∑ p ∈ wide Y, logW Y p ≤ 12*(Y:ℝ)*(log (6*Y:ℕ))^2 := by
  have hl : (1:ℝ)/2 ≤ log 2 := by linarith [log_two_gt_d9]
  have h2 : (0:ℝ) < log 2 := by linarith
  have term (p : ℕ) (h : p ∈ wide Y) :
      0 ≤ logW Y p ∧ logW Y p ≤ 2*(log (6*Y:ℕ))^2 := by
    obtain ⟨hb,hp⟩ := mem_filter.mp h
    have h1 : (1:ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
    have h0 : (0:ℝ) < p := by linarith
    have h3 : (p:ℝ) ≤ (6*Y:ℕ) := by exact_mod_cast (mem_Icc.mp hb).2
    have h4 := log_nonneg ((one_le_div h0).mpr h3)
    have h5 := log_nonneg h1
    unfold logW
    refine ⟨by positivity, (div_le_iff₀ h2).mpr ?_⟩
    have h6 := log_le_log (div_pos (h0.trans_le h3) h0) (div_le_self (h0.trans_le h3).le h1)
    have h7 := mul_le_mul (log_le_log h0 h3) h6 h4 (log_nonneg (h1.trans h3))
    nlinarith [mul_le_mul_of_nonneg_left hl (sq_nonneg (log (6*Y:ℕ)))]
  refine ⟨fun p h => (term p h).1,?_,?_⟩
  · intro p h
    obtain ⟨hp,hu⟩ := mem_Ioc.mp h
    have H : (4:ℝ) ≤ p := by exact_mod_cast (show 4 ≤ p by omega)
    have h1 : 1 ≤ log p := by
      have hh := log_le_log (by norm_num : (0:ℝ)<4) H
      rw [show (4:ℝ)=2^2 by norm_num,log_pow] at hh
      push_cast at hh
      linarith
    have h3 : log 2 ≤ log (((6*Y:ℕ):ℝ)/p) := by
      apply log_le_log (by norm_num)
      rw [le_div_iff₀ (by linarith : (0:ℝ) < p)]
      exact_mod_cast (show 2*p ≤ 6*Y by omega)
    rw [logW,le_div_iff₀ h2,one_mul]
    exact h3.trans (le_mul_of_one_le_left (h2.le.trans h3) h1)
  · have hh := sum_le_card_nsmul (wide Y) (logW Y) _ (fun p h => (term p h).2)
    rw [nsmul_eq_mul] at hh
    have hn : (wide Y).card ≤ 6*Y := (card_filter_le _ _).trans (by simp)
    exact hh.trans ((mul_le_mul_of_nonneg_right (by exact_mod_cast hn :
      ((wide Y).card:ℝ) ≤ 6*Y) (by positivity)).trans_eq (by ring))

theorem wide_character (grh : Ipotesi.GRH) {σ : ℝ} (hs : 1/2 < σ) (hs1 : σ < 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ (Y M : ℕ) [NeZero M], 1 ≤ Y →
    ∀ χ : DirichletCharacter ℂ M, χ ≠ 1 →
    ‖∑ p ∈ wide Y, (logW Y p : ℂ) * χ p‖ ≤
      (B * ((6*Y:ℕ):ℝ)^σ * log (2*M) + √(6*Y:ℕ) * log (6*Y:ℕ)^3 / log 2) / log 2 := by
  obtain ⟨B,hb,H⟩ := hypD_primi_esplicito (Analytic.hypD_of_grh grh) σ hs hs1
  refine ⟨B,hb,?_⟩
  intro Y M _ hy χ hχ
  have hh := H M χ hχ (6*Y:ℕ) (by exact_mod_cast (show 1 ≤ 6*Y by omega))
  rw [Nat.floor_natCast] at hh
  have h2 := log_pos (by norm_num : (1:ℝ) < 2)
  have he (p : ℕ) : (logW Y p : ℂ) * χ p =
      ((log p:ℝ):ℂ) * χ p * ((log (((6*Y:ℕ):ℝ)/p):ℝ):ℂ) / (log 2:ℝ) := by
    rw [logW, Complex.ofReal_div,Complex.ofReal_mul]
    ring
  simp_rw [he]
  rw [← sum_div,norm_div,Complex.norm_real,Real.norm_of_nonneg h2.le]
  exact div_le_div_of_nonneg_right hh h2.le

#print axioms wide_character
#print axioms wide_terms
end
end Korselt.Almost
