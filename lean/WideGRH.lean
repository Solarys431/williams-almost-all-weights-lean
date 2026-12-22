module

public import WideError

@[expose] public section
noncomputable section
namespace Korselt.Almost
open Finset Filter Real
set_option autoImplicit false

theorem wide_bound_grh (grh : Ipotesi.GRH) {θ β C : ℝ} (ht : 0 < θ)
    (hb : 1/2+θ < β) (hb1 : β < 1) (hc : 0 < C) :
    ∀ᶠ Y : ℕ in atTop, ∀ (q M : ℕ) [NeZero M], 1 < q → M ≤ q^2 →
      log q ≤ C*(Y:ℝ)^θ*log Y →
      ∀ χ : DirichletCharacter ℂ M, χ ≠ 1 →
      ‖∑ p ∈ wide Y, (logW Y p : ℂ)*χ p‖ ≤ (Y:ℝ)^β/16 := by
  let σ := (1/2+β-θ)/2
  obtain ⟨B,hB,H⟩ := wide_character grh (show 1/2 < σ by unfold σ; linarith)
    (by unfold σ; linarith)
  have h2 := log_pos (by norm_num : (1:ℝ)<2)
  filter_upwards [conductor_error (show σ+θ < β by unfold σ; linarith) hB hc,
    cube_log (A:=32/(log 2)^2) (by positivity) (show 1/2 < β by linarith),
    eventually_ge_atTop (1:ℕ)] with Y h1 h3 hy q M hM hq hm hq' χ hn
  have he := h1 q M hq (NeZero.pos M) hm hq'
  apply (H Y M hy χ hn).trans
  rw [div_le_iff₀ h2]
  have hs : √(6*Y:ℕ) * log (6*Y:ℕ)^3 / log 2 ≤ (Y:ℝ)^β / 32 * log 2 := by
    field_simp at h3 ⊢
    linarith only [h3]
  linarith only [hs,he]

#print axioms wide_bound_grh
end Korselt.Almost
