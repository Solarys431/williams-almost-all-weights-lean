module

public import SparseExponents

@[expose] public section
noncomputable section
namespace Korselt.Almost
open Finset Filter Real
open scoped Classical
set_option autoImplicit false

def Rich (Y a : ℕ) (z α : ℝ) : Prop := (Y:ℝ)^α ≤ (supply Y a z).card

def SparseFibre (z : ℕ → ℝ) (α : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ Y : ℕ in atTop, (((Icc 1 Y).filter fun a =>
      ¬ Rich Y a (z Y) α).card : ℝ) ≤ ε * Y

theorem rich_options {τ η θ α : ℝ} {k : ℕ}
    (ht : 0 < τ) (pr : Progressions θ (classConst θ))
    (cut : SparsePrune α τ η θ (classConst θ) k) :
    ∀ᶠ X : ℕ in atTop, let Y := scale τ X; ∀ a ∈ Icc 1 Y, Rich Y a (level θ Y) α →
      ∃ S : Finset ℕ, Y ≤ S.card ∧ ∀ q ∈ S, Nonempty
        (Mixing Y a q X τ η (classConst θ*(Y:ℝ)^θ*log Y)) := by
  have ty := Omega22.scale_atTop ht
  have tl := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp ty)
  filter_upwards [ty.eventually pr,cut,ty.eventually_ge_atTop 1,
    tl.eventually_ge_atTop 1] with X hpr hcut h1 hlog
  intro Y a ha hr
  change 1 ≤ Y at h1
  have hp : (0:ℝ) < Y := by exact_mod_cast h1
  change 1 ≤ log Y at hlog
  have hl : 1 ≤ log (3*Y:ℕ) := le_trans hlog
    (log_le_log hp (by exact_mod_cast (show Y ≤ 3*Y by omega)))
  have hlarge : (Y:ℝ)^α ≤ (supply Y a (level θ Y)).card * log (3*Y:ℕ) :=
    le_trans hr (le_mul_of_one_le_right (by positivity) hl)
  let c := 2*(Y:ℝ)^α/Y
  have he : Eligible Y a (level θ Y) (c*Y) := by
    unfold Eligible c
    rw [div_mul_cancel₀ _ hp.ne']
    linarith only [hlarge]
  obtain ⟨T,_,w,L,g,hk,hw,hL,hb,hg,_,hr'⟩ :=
    compatible ha (show 0 < c by unfold c; positivity) he k
  obtain ⟨S,hs,hq⟩ := hpr L g hL hb hg
  refine ⟨S,hs,?_⟩
  intro q hmem
  obtain ⟨hprime,hy,hg',hlog'⟩ := hq q hmem
  apply hcut a q w T (hr' q hprime hy hg') hlog' hk
  exact hlarge.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hw) (by linarith))

#print axioms rich_options
end Korselt.Almost
