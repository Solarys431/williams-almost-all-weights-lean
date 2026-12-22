module

public import Threshold999
public import DirectFibres

@[expose] public section

noncomputable section
namespace Korselt.Almost
open Finset Filter Real
open scoped Classical
set_option autoImplicit false

theorem sparse_of_almost {z : ℕ → ℝ} {c α : ℝ} (hc : 0 < c)
    (hα : α < 1) (H : AlmostSupply z c) : SparseFibre z α := by
  intro ε hε
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (Altezza.crt_le (C:=4/c) hα)
  filter_upwards [H ε hε, ht, eventually_ge_atTop 3] with Y h hb hy
  apply le_trans _ h
  gcongr
  intro he
  have h3 : (3:ℝ) ≤ Y := by exact_mod_cast hy
  have hy0 : (0:ℝ) < Y := by linarith
  have hl : 0 < log ((3*Y : ℕ) : ℝ) := by push_cast; apply log_pos; linarith
  have hu : log ((3*Y : ℕ) : ℝ) ≤ 2 * log Y := by
    push_cast
    rw [log_mul (by norm_num) hy0.ne']
    linarith [Real.log_le_log (by norm_num : (0:ℝ) < 3) h3]
  unfold Rich
  apply le_of_mul_le_mul_right _ hl
  refine le_trans ?_ he
  calc
    _ ≤ (Y:ℝ)^α * (2 * log Y) := mul_le_mul_of_nonneg_left hu (by positivity)
    _ ≤ c * Y / 2 := by
      rw [Real.rpow_one] at hb
      have hb' := mul_le_mul_of_nonneg_left hb hc.le
      rw [← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ hc.ne'] at hb'
      linarith

theorem near_of_almost {θ c : ℝ} (hc : 0 < c)
    (H : AlmostSupply (level θ) c) : NearFull θ :=
  fun _ _ hα => sparse_of_almost hc hα H

#print axioms near_of_almost
#print axioms sparse_of_almost
end Korselt.Almost
