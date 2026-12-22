module

public import ClassSize

@[expose] public section
noncomputable section
namespace Korselt.Almost
open Finset Filter Real
open scoped Classical
set_option autoImplicit false

def classConst (θ : ℝ) := 16 * (2+3*(6:ℝ)^θ)

theorem class_law_grh (grh : Ipotesi.GRH) {θ : ℝ} (ht : 0 < θ) :
    ClassLaw θ (classConst θ) := by
  obtain ⟨C,hC,H⟩ := twist_on_cut grh
  obtain ⟨N,hN⟩ := eventually_atTop.mp (cuts_small C hC)
  filter_upwards [eventually_ge_atTop (max N 4000000000)] with Y hY
  intro L hL hb
  let T := 3*Y*L
  let X := T^16
  have h1 : 3*Y ≤ T := Nat.le_mul_of_pos_right _ hL
  have h2 : L*Y ≤ T := by
    unfold T
    rw [mul_comm L, mul_assoc]
    exact Nat.le_mul_of_pos_left _ (by decide)
  have h3 : 2*L ≤ T := Nat.mul_le_mul_right _ (by omega)
  have h4 : 4*T ≤ X := by
    have H' := Nat.pow_le_pow_right (by omega : 1 ≤ T) (by decide : 2 ≤ 16)
    exact (Nat.mul_le_mul_right T (by omega : 4 ≤ T)).trans (by rwa [← sq])
  have htX : T < X := by omega
  have hm := massaPrimi_ge (T:=T) (X:=X) (by omega) h4
  have hX0 : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hpos : 0 < massaPrimi T X := lt_of_lt_of_le (by positivity) hm
  obtain ⟨he,ha⟩ := hN T (by omega) hL h3 h2
  let S := (Ioc T X).filter Nat.Prime
  let v (p : ℕ) := log p * log ((X:ℝ) / p)
  let μ (i : ↥S) := v i.val / massaPrimi T X
  have : NeZero L := ⟨hL.ne'⟩
  refine ⟨S,μ,?_,?_,?_,?_,?_⟩
  · intro p hp
    obtain ⟨hi,hp⟩ := mem_filter.mp hp
    obtain ⟨hlo,hhi⟩ := mem_Ioc.mp hi
    refine ⟨hp,h1.trans_lt hlo,?_⟩
    exact (log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast hhi : (p:ℝ) ≤ X)).trans
      (size_cut ht (by omega) hL hb)
  · intro i
    obtain ⟨hi,hp⟩ := mem_filter.mp i.property
    have := (mem_Ioc.mp hi).1
    rw [ZMod.isUnit_iff_coprime,hp.coprime_iff_not_dvd]
    exact Nat.not_dvd_of_pos_of_lt hL (by omega)
  · unfold μ
    rw [← sum_div,sum_coe_sort S v]
    exact div_self hpos.ne'
  · intro χ hχ
    simp_rw [μ,Complex.ofReal_div,div_mul_eq_mul_div]
    rw [← sum_div, norm_div, Complex.norm_real,Real.norm_of_nonneg hpos.le,
      sum_coe_sort S (fun p => (v p : ℂ) * χ (p:ZMod L))]
    apply (div_le_iff₀ hpos).mpr
    rw [one_div, inv_mul_eq_div]
    apply (H T X (by omega) htX L χ hχ).trans
    exact he.trans (div_le_div_of_nonneg_right hm (by positivity))
  · intro i
    obtain ⟨hi,hp⟩ := mem_filter.mp i.property
    have hp1 : (1:ℝ) ≤ i.val := by exact_mod_cast hp.one_lt.le
    have hp0 : 0 < (i.val:ℝ) := by linarith
    have hx : (i.val:ℝ) ≤ X := by exact_mod_cast (mem_Ioc.mp hi).2
    have hlog : v i.val ≤ log X ^ 2 := by
      unfold v
      rw [sq]
      exact mul_le_mul (log_le_log hp0 hx)
        (log_le_log (div_pos hX0 hp0) (div_le_self hX0.le hp1))
        (log_nonneg ((one_le_div hp0).mpr hx)) (log_nonneg (hp1.trans hx))
    unfold μ
    rw [div_mul_eq_mul_div,div_le_iff₀ hpos,one_mul]
    exact (mul_le_mul_of_nonneg_right hlog (by positivity)).trans (ha.trans hm)

theorem progressions_grh (grh : Ipotesi.GRH) {θ : ℝ} (ht : 0 < θ) :
    Progressions θ (classConst θ) :=
  progressions_of_law (class_law_grh grh ht)

#print axioms class_law_grh
#print axioms progressions_grh
#check @class_law_grh
end Korselt.Almost
