module

public import Progressions

@[expose] public section
/- Character inversion reused from our Frequencies.lean, without its GRH infrastructure. -/
noncomputable section
namespace Korselt.Almost
open Finset Filter DirichletCharacter
open scoped Classical
set_option autoImplicit false
variable {Ω : Type*} [Fintype Ω] {q : ℕ} [NeZero q]

theorem class_lower (μ : Ω → ℝ) (p : Ω → ℕ) (hn : ∑ i, μ i = 1)
    (hu : ∀ i, μ i ≠ 0 → IsUnit (p i : ZMod q))
    {e : ℝ} (he : 0 ≤ e)
    (hm : ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      ‖∑ i, (μ i : ℂ) * χ (p i)‖ ≤ e)
    {b : ℕ} (hb : IsUnit (b : ZMod q)) :
    1 ≤ (q.totient : ℝ) *
      ((∑ i, if (q:ℤ) ∣ (p i:ℤ) - (b:ℤ) then μ i else 0) + e) := by
  let F := fun χ : DirichletCharacter ℂ q =>
    χ ((b : ZMod q)⁻¹) * ∑ i, (μ i : ℂ) * χ (p i)
  have heq : ∑ χ, F χ = (q.totient : ℂ) *
      ↑(∑ i, if (q:ℤ) ∣ (p i:ℤ) - (b:ℤ) then μ i else 0) := by
    unfold F
    simp_rw [mul_sum]
    rw [sum_comm, Complex.ofReal_sum, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have heq' : ((b : ZMod q) = (p i : ZMod q)) ↔ (q:ℤ) ∣ (p i:ℤ) - (b:ℤ) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast,
        Int.cast_natCast, sub_eq_zero, eq_comm]
    simp_rw [mul_left_comm _ (μ i : ℂ)]
    rw [← mul_sum, sum_char_inv_mul_char_eq ℂ hb]
    by_cases h : (b : ZMod q) = (p i : ZMod q)
    · rw [ite_eq_left h, ite_eq_left (heq'.mp h), mul_comm]
    · rw [ite_eq_right h, ite_eq_right (mt heq'.mpr h)]
      simp
  have h1 : F 1 = 1 := by
    unfold F
    have hbi : IsUnit ((b:ZMod q)⁻¹) := by
      have hh := ZMod.inv_coe_unit hb.unit
      rw [IsUnit.unit_spec] at hh
      rw [hh]
      exact Units.isUnit _
    rw [MulChar.one_apply hbi, one_mul]
    have h : ∀ i, (μ i : ℂ) * (1 : DirichletCharacter ℂ q) (p i) = μ i := by
      intro i
      by_cases hi : μ i = 0
      · simp [hi]
      · rw [MulChar.one_apply (hu i hi), mul_one]
    simp_rw [h]
    rw [← Complex.ofReal_sum, hn, Complex.ofReal_one]
  let T := (univ : Finset (DirichletCharacter ℂ q)).erase 1
  have ht : (T.card : ℝ) ≤ q.totient := by
    have hh := card_le_univ T
    rw [← Nat.card_eq_fintype_card, card_eq_totient_of_hasEnoughRootsOfUnity ℂ q] at hh
    exact_mod_cast hh
  have hh : -(q.totient : ℝ) * e ≤ ∑ χ ∈ T, (F χ).re := by
    calc
      _ ≤ -(T.card : ℝ) * e := mul_le_mul_of_nonneg_right (neg_le_neg ht) he
      _ = ∑ _χ ∈ T, -e := by rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ _ := by
        apply sum_le_sum
        intro χ hχ
        have hnorm : ‖F χ‖ ≤ e :=
          (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
            (χ.norm_le_one _)).trans (hm χ (mem_erase.mp hχ).1))
        exact (neg_le_neg hnorm).trans (abs_le.mp (Complex.abs_re_le_norm _)).1
  rw [← add_sum_erase _ _ (mem_univ 1), h1] at heq
  have hr := congrArg Complex.re heq
  simp only [Complex.add_re, Complex.one_re, Complex.re_sum, Complex.mul_re,
    Complex.natCast_re, Complex.natCast_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero] at hr
  unfold T at hh
  linarith



theorem class_count {Y g : ℕ} (T : Finset ℕ) (μ : ↥T → ℝ)
    (hu : ∀ i : ↥T, IsUnit ((i.val : ℕ) : ZMod q))
    (hn : ∑ i, μ i = 1) (hg : g.Coprime q)
    (he : ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      ‖∑ i, (μ i : ℂ) * χ i.val‖ ≤ 1/(2*(q:ℝ)))
    (ha : ∀ i, μ i * (2*(q:ℝ)*Y) ≤ 1) :
    Y ≤ (T.filter fun n => n ≡ g [MOD q]).card := by
  have pq : (0:ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hh := class_lower μ (fun i : ↥T => i.val) hn (fun i _ => hu i)
    (by positivity : 0 ≤ 1/(2*(q:ℝ))) he (b:=g) (by rwa [ZMod.isUnit_iff_coprime])
  let A := ∑ i : ↥T, if (q:ℤ) ∣ (i.val:ℤ)-(g:ℤ) then μ i else 0
  have h1 : 1 ≤ (q:ℝ) * (A + 1/(2*(q:ℝ))) := by
    refine hh.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.totient_le q) ?_)
    by_contra! h
    exact (not_lt_of_ge hh) (lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos (by positivity) h.le) zero_lt_one)
  have lo : 1 ≤ A * (2*(q:ℝ)) := by
    rw [mul_add,mul_one_div,show (q:ℝ)/(2*q)=1/2 by field_simp] at h1
    linarith
  have th : (Y:ℝ) ≤ ((T.filter fun n => n ≡ g [MOD q]).card:ℝ) := by
    apply le_trans (show (Y:ℝ) ≤ A * (2*(q:ℝ)*Y) by
      rw [← mul_assoc]
      exact le_mul_of_one_le_left (by positivity) lo)
    rw [show ((T.filter fun n => n ≡ g [MOD q]).card:ℝ) =
          ∑ i : ↥T, if i.val ≡ g [MOD q] then (1:ℝ) else 0 by
        rw [sum_coe_sort T (fun i => if i ≡ g [MOD q] then (1:ℝ) else 0),← sum_filter]
        simp]
    unfold A
    rw [sum_mul]
    apply sum_le_sum
    intro i _
    have iff : (q:ℤ) ∣ (i.val:ℤ) - (g:ℤ) ↔ i.val ≡ g [MOD q] :=
      Nat.modEq_iff_dvd.symm.trans ⟨Nat.ModEq.symm,Nat.ModEq.symm⟩
    by_cases h : i.val ≡ g [MOD q]
    · rw [ite_eq_left (iff.mpr h),ite_eq_left h]; exact ha i
    · rw [ite_eq_right (mt iff.mp h),ite_eq_right h,zero_mul]
  exact_mod_cast th
/-- Weighted character input, uniform in the reduced class. -/
def ClassLaw (θ C : ℝ) : Prop :=
  ∀ᶠ Y : ℕ in atTop, ∀ L : ℕ, 0 < L →
    L ≤ (12*Y^2)^⌊level θ Y⌋₊ →
    ∃ T : Finset ℕ, ∃ μ : ↥T → ℝ,
      (∀ q ∈ T, q.Prime ∧ 3*Y < q ∧ Real.log q ≤ C*(Y:ℝ)^θ*Real.log Y) ∧
      (∀ i : ↥T, IsUnit ((i.val : ℕ) : ZMod L)) ∧ (∑ i, μ i = 1) ∧
      (∀ χ : DirichletCharacter ℂ L, χ ≠ 1 →
      ‖∑ i, (μ i : ℂ) * χ i.val‖ ≤ 1/(2*(L:ℝ))) ∧
      (∀ i, μ i * (2*(L:ℝ)*Y) ≤ 1)

theorem progressions_of_law {θ C : ℝ} (h : ClassLaw θ C) : Progressions θ C := by
  filter_upwards [h] with Y H
  intro L g hL hb hg
  have : NeZero L := ⟨hL.ne'⟩
  obtain ⟨T,μ,hT,hu,hn,he,ha⟩ := H L hL hb
  refine ⟨_,class_count T μ hu hn hg he ha,?_⟩
  intro p hp
  obtain ⟨hp',hh⟩ := mem_filter.mp hp
  exact ⟨(hT p hp').1, (hT p hp').2.1, hh, (hT p hp').2.2⟩

#print axioms progressions_of_law
#print axioms class_count
end Korselt.Almost
