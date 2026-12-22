module

public import Korselt.Ipotesi

@[expose] public section

/-! GRH is an argument, not an axiom. We need nonvanishing both in
the open critical strip and on its right boundary and beyond. -/
set_option autoImplicit false
noncomputable section
namespace Korselt.Analytic
open DirichletCharacter Complex Set Filter
open scoped Topology

def rightHalf : Set ℂ := {s | 1/2 < s.re}

theorem right_open : IsOpen rightHalf := isOpen_lt continuous_const continuous_re

theorem right_sc : IsSimplyConnected rightHalf := by
  have hc : Convex ℝ rightHalf := convex_halfSpace_re_gt _
  let : ContractibleSpace rightHalf := hc.contractibleSpace ⟨1,by norm_num [rightHalf]⟩
  unfold IsSimplyConnected
  infer_instance

variable {m : ℕ} [NeZero m] {χ : DirichletCharacter ℂ m}

theorem zero_free (grh : Ipotesi.GRH) (hn : χ ≠ 1) {s : ℂ} (hs : s ∈ rightHalf) :
    LFunction χ s ≠ 0 := by
  change 1/2 < s.re at hs
  rcases lt_or_ge s.re 1 with h|h
  · intro hz
    exact hs.ne' (grh m χ s (by linarith) h hz)
  · exact LFunction_ne_zero_of_one_le_re χ (Or.inl hn) h

theorem holomorphic_quotient (grh : Ipotesi.GRH) (hn : χ ≠ 1) :
    DifferentiableOn ℂ (fun s => -deriv (LFunction χ) s / LFunction χ s) rightHalf := by
  have h := differentiable_LFunction hn
  exact h.deriv.differentiableOn.neg.div h.differentiableOn fun _ hs => zero_free grh hn hs

theorem log_branch (grh : Ipotesi.GRH) (hn : χ ≠ 1) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F rightHalf ∧
      ∀ s ∈ rightHalf, exp (F s) = LFunction χ s ∧
        HasDerivAt F (deriv (LFunction χ) s / LFunction χ s) s := by
  have hd := differentiable_LFunction hn
  have h0 : 0 ∉ LFunction χ '' rightHalf := by
    rintro ⟨s,hs,h⟩
    exact zero_free grh hn hs h
  obtain ⟨F,hF,h⟩ := Complex.exists_continuousOn_eqOn_exp_comp right_sc right_open
    hd.continuous.continuousOn h0
  have d (s : ℂ) (hs : s ∈ rightHalf) :
      HasDerivAt F (deriv (LFunction χ) s / LFunction χ s) s := by
    have hc : ContinuousAt F s := hF.continuousAt (right_open.mem_nhds hs)
    have he : exp ∘ F =ᶠ[𝓝 s] LFunction χ := by
      filter_upwards [right_open.mem_nhds hs] with z hz
      exact h hz
    have hh := HasDerivAt.of_comp_left hc (Complex.hasDerivAt_exp (F s))
      (hd s).hasDerivAt (Complex.exp_ne_zero _) he
    rw [show exp (F s) = LFunction χ s from h hs] at hh
    exact hh
  exact ⟨F,fun s hs => (d s hs).differentiableAt.differentiableWithinAt,
    fun s hs => ⟨h hs, d s hs⟩⟩

#print axioms zero_free
#print axioms holomorphic_quotient
#print axioms log_branch
end Korselt.Analytic
