module

public import MakeMix

@[expose] public section
noncomputable section
namespace Korselt.Almost
open Finset Filter Real
set_option autoImplicit false

theorem poly_margin {a b C : ℝ} (hc : 0 < C) (h : a < b) :
    ∀ᶠ Y : ℕ in atTop, C * (Y:ℝ)^a * log (6*Y:ℕ)^2 ≤ (Y:ℝ)^b := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have he := (isLittleO_log_rpow_rpow_atTop 2 (show 0 < b-a by linarith)).bound
    (by positivity : 0 < 1 / (4*C))
  filter_upwards [ht.eventually he, eventually_ge_atTop (6:ℕ)] with Y hY hy
  have h6 : (6:ℝ) ≤ Y := by exact_mod_cast hy
  have hp : (0:ℝ) < Y := by linarith
  change ‖log Y ^ (2:ℝ)‖ ≤ 1 / (4*C) * ‖(Y:ℝ)^(b-a)‖ at hY
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),
    Real.rpow_ofNat] at hY
  have hl : log (6*(Y:ℝ)) ≤ 2*log Y := by
    rw [log_mul (by norm_num) hp.ne']
    linarith [log_le_log (by norm_num : (0:ℝ)<6) h6]
  have h2 := pow_le_pow_left₀ (log_nonneg (by linarith)) hl 2
  push_cast
  have h3 : 4*C * log Y^2 ≤ (Y:ℝ)^(b-a) :=
    (mul_le_mul_of_nonneg_left hY (by positivity : 0 ≤ 4*C)).trans_eq (by
      rw [← mul_assoc, mul_one_div_cancel (by positivity),one_mul])
  apply le_trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  have heq : (Y:ℝ)^a * (Y:ℝ)^(b-a) = (Y:ℝ)^b := by
    rw [← rpow_add hp,show a+(b-a) = b by ring]
  exact (le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_left h3
    (by positivity : 0 ≤ (Y:ℝ)^a)).trans_eq heq)

def capK (δ : ℝ) (Y : ℕ) := ⌊(Y:ℝ)^δ⌋₊
def radius (δ : ℝ) (Y : ℕ) := 1/(100 * (capK δ Y:ℝ))

theorem cap_lower {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ Y : ℕ in atTop, 1 ≤ capK δ Y ∧ (Y:ℝ)^δ ≤ 2*(capK δ Y:ℝ) := by
  have hh : Tendsto (fun n : ℕ => (n:ℝ)^δ) atTop atTop :=
    (tendsto_rpow_atTop hd).comp tendsto_natCast_atTop_atTop
  filter_upwards [hh.eventually_ge_atTop 2] with Y h
  have he : (Y:ℝ)^δ < (capK δ Y:ℝ)+1 := Nat.lt_floor_add_one _
  have hk : (1:ℝ) ≤ capK δ Y := by linarith
  exact ⟨by exact_mod_cast hk,by linarith⟩

theorem cap_budget {δ β : ℝ} (hd : 0 < δ) (hb : 1 < β+δ) :
    ∀ᶠ Y : ℕ in atTop, ∀ N : ℕ, (Y:ℝ)^β ≤ N →
      384*(Y:ℝ)*log (6*Y:ℕ)^2 ≤ (capK δ Y:ℝ) * N := by
  filter_upwards [cap_lower hd,poly_margin (C:=768) (by norm_num) hb,
    eventually_ge_atTop (1:ℕ)] with Y h he hy N hn
  have hp : (0:ℝ) < Y := by exact_mod_cast hy
  rw [rpow_one,rpow_add hp] at he
  have hh := mul_le_mul hn h.2 (by positivity) (by positivity)
  linarith only [he,hh]

theorem radius_terms {Y : ℕ} {δ : ℝ} (hk : 1 ≤ capK δ Y) :
    0 < radius δ Y ∧ 2*π*radius δ Y ≤ 1/2 ∧
      6 * radius δ Y * ((Nat.log 2 (capK δ Y):ℝ)+1) ≤ 1/2 := by
  have h : (1:ℝ) ≤ capK δ Y := by exact_mod_cast hk
  have hp : (0:ℝ) < capK δ Y := by linarith
  have hl : (Nat.log 2 (capK δ Y):ℝ) ≤ capK δ Y :=
    Nat.cast_le.mpr (Nat.log_le_self _ _)
  unfold radius
  refine ⟨by positivity,?_,?_⟩
  · field_simp
    linarith [Real.pi_lt_four]
  · field_simp
    linarith

#print axioms radius_terms
#print axioms cap_budget
#print axioms poly_margin
end Korselt.Almost
