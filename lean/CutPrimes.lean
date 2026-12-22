module

public import HypD
public import Korselt.PotenzeProprie
public import Korselt.PrimiDiadici
public import ClassCount

@[expose] public section

/- Adapted from the earlier ClasseArbitraria; no use of a proof of GRH. -/
set_option autoImplicit false
noncomputable section
namespace Korselt.Almost
open Finset DirichletCharacter
open scoped Classical

/-- La massa dei primi fra `T` e `X`, col peso `log p · log (X/p)`. -/
def massaPrimi (T X : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Ioc T X).filter Nat.Prime, Real.log p * Real.log ((X:ℝ) / p)

theorem somma_spezza_complessa {T X : ℕ} (hTX : T ≤ X) (f : ℕ → ℂ) :
    ∑ p ∈ (Finset.Icc 1 X).filter Nat.Prime, f p =
      ∑ p ∈ (Finset.Icc 1 T).filter Nat.Prime, f p +
        ∑ p ∈ (Finset.Ioc T X).filter Nat.Prime, f p := by
  have hsplit : (Finset.Icc 1 X).filter Nat.Prime =
      (Finset.Icc 1 T).filter Nat.Prime ∪ (Finset.Ioc T X).filter Nat.Prime := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩
      by_cases h : i ≤ T
      · exact Or.inl ⟨⟨h1, h⟩, hp⟩
      · exact Or.inr ⟨⟨by omega, h2⟩, hp⟩
    · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩)
      · exact ⟨⟨h1, by omega⟩, hp⟩
      · exact ⟨⟨hp.pos, h2⟩, hp⟩
  have hdisj : Disjoint ((Finset.Icc 1 T).filter Nat.Prime)
      ((Finset.Ioc T X).filter Nat.Prime) := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    rw [Finset.mem_filter, Finset.mem_Icc] at h1
    rw [Finset.mem_filter, Finset.mem_Ioc] at h2
    omega
  rw [hsplit, Finset.sum_union hdisj]
/-- La massa è almeno `X/40` quando `4T ≤ X` e `X ≥ 4·10^9`. -/
theorem massaPrimi_ge {T X : ℕ} (hX : 4000000000 ≤ X) (hT : 4 * T ≤ X) :
    (X:ℝ) / 40 ≤ massaPrimi T X := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = X / 4 := ⟨_, rfl⟩
  have hn9 : 1000000000 ≤ n := by omega
  have h := primi_diadici n hn9
  have hXr : (4000000000 : ℝ) ≤ X := by exact_mod_cast hX
  have hX0 : (0:ℝ) < X := by linarith
  have hnr : (1000000000 : ℝ) ≤ n := by exact_mod_cast hn9
  have hn0 : (0:ℝ) < n := by linarith
  have hnX : (X:ℝ) ≤ 4 * (n:ℝ) + 3 := by exact_mod_cast (show X ≤ 4 * n + 3 by omega)
  have h4n : 4 * (n:ℝ) ≤ X := by exact_mod_cast (show 4 * n ≤ X by omega)
  have hL2 := Real.log_two_gt_d9
  have hL2' : 0 < Real.log 2 := by linarith
  have hLn : Real.log 2 ≤ Real.log (n:ℝ) := Real.log_le_log (by norm_num) (by linarith)
  have hlog2n : Real.log (2 * (n:ℝ)) = Real.log 2 + Real.log n :=
    Real.log_mul (by norm_num) hn0.ne'
  rw [hlog2n] at h
  have hb0 : (0:ℝ) ≤ (primiDiadici n : ℝ) := Nat.cast_nonneg _
  have hbl : (n:ℝ) / 5 ≤ (primiDiadici n : ℝ) * Real.log n := by
    have h2 : (primiDiadici n : ℝ) * (Real.log 2 + Real.log n) ≤
        (primiDiadici n : ℝ) * (2 * Real.log n) :=
      mul_le_mul_of_nonneg_left (by linarith) hb0
    linarith
  -- dal basso con i primi di (n, 2n]
  have hsub : (Finset.Ioc n (2 * n)).filter Nat.Prime ⊆ (Finset.Ioc T X).filter Nat.Prime := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_Ioc] at hp ⊢
    exact ⟨⟨by omega, by omega⟩, hp.2⟩
  have hnonneg : ∀ p ∈ (Finset.Ioc T X).filter Nat.Prime,
      p ∉ (Finset.Ioc n (2 * n)).filter Nat.Prime →
      0 ≤ Real.log p * Real.log ((X:ℝ) / p) := by
    intro p hp _
    rw [Finset.mem_filter, Finset.mem_Ioc] at hp
    have hp1 : (1:ℝ) ≤ p := by exact_mod_cast hp.2.one_lt.le
    have hpX : (p:ℝ) ≤ X := by exact_mod_cast hp.1.2
    exact mul_nonneg (Real.log_nonneg hp1)
      (Real.log_nonneg ((one_le_div (by linarith)).mpr hpX))
  have hterm : ∀ p ∈ (Finset.Ioc n (2 * n)).filter Nat.Prime,
      Real.log n * Real.log 2 ≤ Real.log p * Real.log ((X:ℝ) / p) := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_Ioc] at hp
    have hpn : (n:ℝ) ≤ p := by exact_mod_cast hp.1.1.le
    have hp2n : (p:ℝ) ≤ 2 * n := by exact_mod_cast hp.1.2
    have hp0 : (0:ℝ) < p := by linarith
    have a1 : Real.log (n:ℝ) ≤ Real.log p := Real.log_le_log hn0 hpn
    have a2 : Real.log 2 ≤ Real.log ((X:ℝ) / p) := by
      refine Real.log_le_log (by norm_num) ?_
      rw [le_div_iff₀ hp0]
      linarith
    exact mul_le_mul a1 a2 hL2'.le (le_trans (by linarith) a1)
  have hmass : (primiDiadici n : ℝ) * (Real.log n * Real.log 2) ≤ massaPrimi T X := by
    unfold massaPrimi
    calc (primiDiadici n : ℝ) * (Real.log n * Real.log 2)
        = ∑ _p ∈ (Finset.Ioc n (2 * n)).filter Nat.Prime, Real.log n * Real.log 2 := by
          rw [sum_const, nsmul_eq_mul]
          rfl
      _ ≤ ∑ p ∈ (Finset.Ioc n (2 * n)).filter Nat.Prime,
            Real.log p * Real.log ((X:ℝ) / p) := sum_le_sum hterm
      _ ≤ ∑ p ∈ (Finset.Ioc T X).filter Nat.Prime, Real.log p * Real.log ((X:ℝ) / p) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub hnonneg
  have h5 : (n:ℝ) / 5 * Real.log 2 ≤ (primiDiadici n : ℝ) * Real.log n * Real.log 2 :=
    mul_le_mul_of_nonneg_right hbl hL2'.le
  have h6 : (n:ℝ) / 5 * 0.6931471803 ≤ (n:ℝ) / 5 * Real.log 2 :=
    mul_le_mul_of_nonneg_left hL2.le (by linarith)
  have e : (primiDiadici n : ℝ) * (Real.log n * Real.log 2) =
      (primiDiadici n : ℝ) * Real.log n * Real.log 2 := by ring
  rw [e] at hmass
  linarith

theorem twist_on_cut (grh : Ipotesi.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ T X : ℕ, 1 ≤ T → T < X → ∀ (d : ℕ) [NeZero d],
      ∀ χ : DirichletCharacter ℂ d, χ ≠ 1 →
      ‖∑ p ∈ (Finset.Ioc T X).filter Nat.Prime,
        ((Real.log p * Real.log ((X:ℝ) / p) : ℝ) : ℂ) * χ (p : ZMod d)‖ ≤
        C * (X:ℝ)^(3/4:ℝ) * Real.log (2 * d) + Real.sqrt X * (Real.log X)^3 / Real.log 2 +
          T * (Real.log X)^2 := by
  obtain ⟨C,hC,H⟩ := hypD_primi_esplicito (Analytic.hypD_of_grh grh) (3/4)
    (by norm_num) (by norm_num)
  refine ⟨C,hC,?_⟩
  intro T X hT hTX d _ χ hχ
  have hX1 : (1:ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hX0 : (0:ℝ) < X := by linarith
  have hlogX : 0 ≤ Real.log (X:ℝ) := Real.log_nonneg hX1
  have hfull := H d χ hχ (X:ℝ) hX1
  rw [Nat.floor_natCast] at hfull
  have hrew : ∀ p : ℕ, ((Real.log p : ℝ) : ℂ) * χ (p : ZMod d) *
      ((Real.log ((X:ℝ) / p) : ℝ) : ℂ) =
      ((Real.log p * Real.log ((X:ℝ) / p) : ℝ) : ℂ) * χ (p : ZMod d) := by
    intro p
    rw [Complex.ofReal_mul]
    ring
  simp_rw [hrew] at hfull
  have hsp := somma_spezza_complessa hTX.le
    (fun p => ((Real.log p * Real.log ((X:ℝ) / p) : ℝ) : ℂ) * χ (p : ZMod d))
  have hsmall : ‖∑ p ∈ (Finset.Icc 1 T).filter Nat.Prime,
      ((Real.log p * Real.log ((X:ℝ) / p) : ℝ) : ℂ) * χ (p : ZMod d)‖ ≤
      (T:ℝ) * (Real.log X)^2 := by
    calc ‖∑ p ∈ (Finset.Icc 1 T).filter Nat.Prime,
          ((Real.log p * Real.log ((X:ℝ) / p) : ℝ) : ℂ) * χ (p : ZMod d)‖
        ≤ ∑ p ∈ (Finset.Icc 1 T).filter Nat.Prime,
            ‖((Real.log p * Real.log ((X:ℝ) / p) : ℝ) : ℂ) * χ (p : ZMod d)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _p ∈ (Finset.Icc 1 T).filter Nat.Prime, (Real.log X)^2 := by
          refine sum_le_sum fun p hp => ?_
          rw [Finset.mem_filter, Finset.mem_Icc] at hp
          have hp1 : (1:ℝ) ≤ p := by exact_mod_cast hp.1.1
          have hpX : (p:ℝ) ≤ X := by exact_mod_cast (show p ≤ X by omega)
          have hp0 : (0:ℝ) < p := by linarith
          have a1 : 0 ≤ Real.log (p:ℝ) := Real.log_nonneg hp1
          have a2 : Real.log (p:ℝ) ≤ Real.log X := Real.log_le_log hp0 hpX
          have b1 : 0 ≤ Real.log ((X:ℝ) / p) :=
            Real.log_nonneg ((one_le_div hp0).mpr hpX)
          have b2 : Real.log ((X:ℝ) / p) ≤ Real.log X :=
            Real.log_le_log (div_pos hX0 hp0) (div_le_self hX0.le hp1)
          have hprod : Real.log (p:ℝ) * Real.log ((X:ℝ) / p) ≤ (Real.log X)^2 := by
            rw [sq]
            exact mul_le_mul a2 b2 b1 hlogX
          calc ‖((Real.log p * Real.log ((X:ℝ) / p) : ℝ) : ℂ) * χ (p : ZMod d)‖
              ≤ ‖((Real.log p * Real.log ((X:ℝ) / p) : ℝ) : ℂ)‖ * 1 :=
                (norm_mul_le _ _).trans
                  (mul_le_mul_of_nonneg_left (χ.norm_le_one _) (norm_nonneg _))
            _ = Real.log p * Real.log ((X:ℝ) / p) := by
                rw [mul_one, Complex.norm_real, Real.norm_eq_abs,
                  abs_of_nonneg (mul_nonneg a1 b1)]
            _ ≤ (Real.log X)^2 := hprod
      _ = (((Finset.Icc 1 T).filter Nat.Prime).card : ℝ) * (Real.log X)^2 := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ (T:ℝ) * (Real.log X)^2 := by
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          have hcard : ((Finset.Icc 1 T).filter Nat.Prime).card ≤ T := by
            refine (Finset.card_filter_le _ _).trans ?_
            simp
          exact_mod_cast hcard
  have hdiff : ∑ p ∈ (Finset.Ioc T X).filter Nat.Prime,
      ((Real.log p * Real.log ((X:ℝ) / p) : ℝ) : ℂ) * χ (p : ZMod d) =
      ∑ p ∈ (Finset.Icc 1 X).filter Nat.Prime,
        ((Real.log p * Real.log ((X:ℝ) / p) : ℝ) : ℂ) * χ (p : ZMod d) -
      ∑ p ∈ (Finset.Icc 1 T).filter Nat.Prime,
        ((Real.log p * Real.log ((X:ℝ) / p) : ℝ) : ℂ) * χ (p : ZMod d) := by
    rw [hsp]
    ring
  rw [hdiff]
  refine (norm_sub_le _ _).trans ?_
  linarith
#print axioms twist_on_cut
#print axioms massaPrimi_ge
end Korselt.Almost
