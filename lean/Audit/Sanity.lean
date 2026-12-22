module

public import IntegerConclusion

@[expose] public section

noncomputable section
namespace Korselt.Almost.Window
open Finset Filter
open scoped Classical
set_option autoImplicit false

/-- At this level every vertex in the box is accepted. This tests the
definition, not the sub-square-root regime of the main result. -/
theorem full_level : FriableForms (fun Y => (4:ℝ)*Y) 1 := by
  intro s _ e he
  refine Eventually.of_forall fun Y => ?_
  have mixed_eq : mixed Y (4*Y) (smoothFlag (4*Y)) s = ((window Y (4*Y)).card:ℝ) := by
    calc
      _ = ∑ _p ∈ window Y (4*Y), (1:ℝ) := by
        refine sum_congr rfl fun p hp => prod_eq_one fun i _ => ?_
        unfold smoothFlag
        apply ite_eq_left
        intro q hq
        have h := in_window.mp hp i
        have hx := Nat.le_of_dvd (show 0 < (points p i).toNat by omega) (Nat.dvd_of_mem_primeFactors hq)
        exact_mod_cast (show q ≤ 4*Y by omega)
      _ = _ := by simp
  rw [mixed_eq,one_pow,mul_one,sub_self,abs_zero]
  positivity

theorem no_truncation {a Y p : ℕ} {z : ℝ} (ha : a ≤ Y) (hp : p ∈ supply Y a z) :
    a < p ∧ 0 < (p-a)*(p+a) ∧ ((p-a : ℕ) : ℤ) = (p:ℤ)-a := by
  have hh := (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
  exact ⟨by omega,Nat.mul_pos (by omega) (by omega), Nat.cast_sub (show a ≤ p by omega)⟩

theorem three_primes : ({29,31,41} : Finset ℕ) ⊆ supply 14 1 (level (12/25) 14) := by
  have h7 : (7:ℝ) ≤ level (12/25) 14 := by
    unfold level
    apply le_of_pow_le_pow_left₀ (by decide : (25:ℕ) ≠ 0) (by positivity)
    rw [← Real.rpow_mul_natCast (by positivity),show (12/25:ℝ)*(↑(25:ℕ):ℝ) = ↑(12:ℕ) by norm_num,
        Real.rpow_natCast]
    norm_num
  have hf : ∀ p ∈ ({29,31,41} : Finset ℕ),
      ∀ q ∈ ((p-1)*(p+1)).primeFactors, q ≤ 7 := by
    simp only [mem_insert, mem_singleton]
    intro p hp q hq
    have d := Nat.dvd_of_mem_primeFactors hq
    have pr := Nat.prime_of_mem_primeFactors hq
    have e : (p-1)*(p+1) ∣ (2*3*5*7)^6 := by
      rcases hp with rfl | rfl | rfl <;> norm_num
    have g := pr.dvd_of_dvd_pow (d.trans e)
    simp only [pr.dvd_mul] at g
    rcases g with ((h|h)|h)|h <;> exact (Nat.le_of_dvd (by norm_num) h).trans (by norm_num)
  intro p hp
  refine mem_filter.mpr ⟨?_,fun q hq => le_trans ?_ h7⟩
  · have hb : ({29,31,41} : Finset ℕ) ⊆ (Ioc (2*14) (3*14)).filter Nat.Prime := by decide
    exact hb hp
  · exact_mod_cast hf p hp q hq

#print axioms three_primes
#print axioms full_level
#print axioms no_truncation
end Korselt.Almost.Window
