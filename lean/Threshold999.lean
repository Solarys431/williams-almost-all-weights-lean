module

public import NearFull

@[expose] public section
noncomputable section
namespace Korselt.Almost
open Finset Filter Real
open scoped Classical
set_option autoImplicit false

theorem choice_of_prune (grh : Ipotesi.GRH) {α θ τ η : ℝ} {k : ℕ} (ht : 0 < θ)
    (hθ : θ < τ) (he : 0 < η) (hs : τ+η < 1) :
    SparsePrune α τ η θ (classConst θ) k → InnerRich (level θ) α τ η := by
  intro hk
  have htau := ht.trans hθ
  have tl := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (Omega22.scale_atTop htau))
  filter_upwards [rich_options htau (progressions_grh grh ht) hk,
    atom_cost htau he hs, Altezza.altezza_crt (C:=classConst θ) htau (by linarith) hθ,
    tl.eventually_gt_atTop 1,(Omega22.scale_atTop htau).eventually_ge_atTop 1]
    with X h ha hh hl h1
  let Y := scale τ X
  refine distinct_reps (Icc 1 Y) (fun a q => Rich Y a (level θ Y) α →
    Nonempty (Spectral Y a q X (exactLow τ Y) (exactHigh τ Y) ((X:ℝ)^(1-τ-η)))) ?_
  intro a hi
  by_cases hg : Rich Y a (level θ Y) α
  · obtain ⟨T,ht',hT⟩ := h a hi hg
    refine ⟨T,by simpa using ht',?_⟩
    intro q hq _
    obtain ⟨p⟩ := hT q hq
    let := p.group
    let := p.fin
    have hd : (0:ℝ) < Fintype.card p.G := by exact_mod_cast Fintype.card_pos
    refine ⟨(p.complete hl (ha _ _ hd p.hpos p.groupSize p.decay)).complete ?_⟩
    intro m hm
    change 1 ≤ scale τ X at h1
    apply le_trans _ (hh m hm)
    exact Nat.mul_le_mul_left m (Nat.pow_le_pow_right (by omega) (Nat.floor_le_ceil _))
  · exact ⟨Icc 1 Y, le_rfl, fun _ _ he' => (hg he').elim⟩


theorem explicit_choice (grh : Ipotesi.GRH) :
    InnerRich (level (12/25)) (999/1000) (99/100) (9/1000) := by
  have H := units_of_rows (β:=9989/10000) (τ:=99/100) (η:=9/1000) (θ:=12/25)
    grh (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (bounded_mix_proved (δ:=1/100) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  apply choice_of_prune (k:=120000) grh (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact sparse_prune (d:=1/40000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) H

theorem density_999 (grh : Ipotesi.GRH)
    (h : SparseFibre (level (12/25)) (999/1000)) :
    Tendsto (fun N : ℕ => ((Densita.good (247 / 250) N).card : ℝ) / N) atTop (nhds 1) :=
  Densita.sparse_247 (by norm_num) (by norm_num) (by norm_num) h (explicit_choice grh)

#print axioms density_999
#check @density_999
end Korselt.Almost
