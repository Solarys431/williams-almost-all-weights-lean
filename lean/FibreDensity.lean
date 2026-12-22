module

public import DirectFibres

@[expose] public section
noncomputable section
namespace Korselt.Almost.Densita
open Finset Filter Real Korselt.Almost
set_option autoImplicit false
/- Exact-window variant of the interpolation by Opus, with the original findings unchanged. -/
theorem fibres_bad {z : ℕ → ℝ} {c τ η η' : ℝ} (hηpos : 0 < η) (hητ : η < τ) (hη' : 0 < η')
    (hsum : τ + η' < 1) (H : AlmostSupply z c) (D : InnerSupply z c τ η') (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ((bad η N).card : ℝ) ≤ ε * N := by
  have hτ : 0 < τ := by linarith
  have hτ1 : τ ≤ 1 := by linarith
  set K : ℝ := 2 * (2 : ℝ) ^ (1 / τ) with hKdef
  have hK : 0 < K := by positivity
  have hκ : 0 < 1 - τ - η' := by linarith
  have hsc : Tendsto (scale τ) atTop atTop := Omega22.scale_atTop hτ
  have hfam := lower_from_fibres H hsc D (ε / K) (by positivity)
  have hE1 := scale_pow_le_log hτ hτ1
  have hE1' := hsc.eventually
    (esponente_vince (C := Real.log 2) (κ := 1 - τ - η') hητ hκ)
  have hE2 := hsc.eventually (low_grande (τ := τ) hητ)
  have hE3 := scale_succ_le hτ
  -- a ogni scala, gli eccezionali sono pochi, e la scala non salta
  have hall : ∀ᶠ X : ℕ in atTop,
      ((bad η (scale τ X)).card : ℝ) ≤ ε / K * scale τ X ∧
        (scale τ (X + 1) : ℝ) ≤ K * scale τ X := by
    filter_upwards [hfam, hE1, hE1', hE2, hE3, eventually_ge_atTop 2] with X hF h1 h1' h2 h3 hX2
    refine ⟨?_, h3⟩
    obtain ⟨G, Q, V, -, hGcard, -, hV⟩ := hF
    refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) hGcard
    intro a ha
    simp only [bad, mem_filter] at ha
    obtain ⟨haI, hbad⟩ := ha
    refine mem_sdiff.mpr ⟨haI, fun haG => hbad ?_⟩
    obtain ⟨hcard, hcap⟩ := hV a haG
    have haY : a ≤ scale τ X := (mem_Icc.mp haI).2
    have haη : (a : ℝ) ^ η ≤ ((scale τ X : ℕ) : ℝ) ^ η :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast haY) hηpos.le
    have hX0 : (0 : ℝ) < X := by
      have : (2 : ℝ) ≤ X := by exact_mod_cast hX2
      linarith
    refine ⟨V a, ?_, fun n hn => ⟨(hcap n hn).1, ?_⟩⟩
    · calc (2 : ℝ) ^ ⌊(a : ℝ) ^ η⌋₊ = (2 : ℝ) ^ ((⌊(a : ℝ) ^ η⌋₊ : ℕ) : ℝ) :=
            (Real.rpow_natCast _ _).symm
        _ ≤ (2 : ℝ) ^ (((scale τ X : ℕ) : ℝ) ^ η) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num)
              ((Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans haη)
        _ = Real.exp (Real.log 2 * ((scale τ X : ℕ) : ℝ) ^ η) := Real.rpow_def_of_pos (by norm_num) _
        _ < Real.exp ((1 - τ - η') * ((scale τ X : ℕ) : ℝ) ^ τ) := Real.exp_lt_exp.mpr h1'
        _ ≤ Real.exp ((1 - τ - η') * Real.log X) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h1 hκ.le)
        _ = (X : ℝ) ^ (1 - τ - η') := by rw [Real.rpow_def_of_pos hX0, mul_comm]
        _ ≤ (V a).card := hcard
    · have hc : ((low τ (scale τ X) : ℕ) : ℝ) + 1 ≤ (n.primeFactors.card : ℝ) := by
        exact_mod_cast (weaken (hcap n hn)).2.2.1
      linarith
  -- da una scala a ogni N
  obtain ⟨X1, hX1⟩ := eventually_atTop.mp hall
  filter_upwards [eventually_gt_atTop (scale τ X1)] with N hN
  have hex : ∃ X, X1 ≤ X ∧ N ≤ scale τ X := by
    obtain ⟨X2, hX2⟩ := eventually_atTop.mp (hsc.eventually_ge_atTop N)
    exact ⟨max X1 X2, le_max_left _ _, hX2 _ (le_max_right _ _)⟩
  classical
  have hspec := Nat.find_spec hex
  have hne : Nat.find hex ≠ X1 := by
    intro h
    rw [h] at hspec
    omega
  have hgt : X1 < Nat.find hex := lt_of_le_of_ne hspec.1 (Ne.symm hne)
  have hprev : ¬ (X1 ≤ Nat.find hex - 1 ∧ N ≤ scale τ (Nat.find hex - 1)) :=
    Nat.find_min hex (by omega)
  have hprev' : scale τ (Nat.find hex - 1) < N := by
    by_contra h
    exact hprev ⟨by omega, not_lt.mp h⟩
  have hstep := (hX1 (Nat.find hex - 1) (by omega)).2
  rw [show Nat.find hex - 1 + 1 = Nat.find hex by omega] at hstep
  have hbadX := (hX1 (Nat.find hex) hspec.1).1
  have hYN : (scale τ (Nat.find hex) : ℝ) ≤ K * N :=
    hstep.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hprev'.le) hK.le)
  calc ((bad η N).card : ℝ) ≤ (bad η (scale τ (Nat.find hex))).card := by
        exact_mod_cast card_le_card (bad_mono hspec.2)
    _ ≤ ε / K * scale τ (Nat.find hex) := hbadX
    _ ≤ ε / K * (K * N) := mul_le_mul_of_nonneg_left hYN (by positivity)
    _ = ε * N := by field_simp


theorem fibres_limit {z : ℕ → ℝ} {c τ η η' : ℝ} (hηpos : 0 < η) (hητ : η < τ) (hη' : 0 < η')
    (hsum : τ + η' < 1) (H : AlmostSupply z c) (D : InnerSupply z c τ η') :
    Tendsto (fun N : ℕ => ((bad η N).card : ℝ) / N) atTop (nhds 0) ∧
    Tendsto (fun N : ℕ => ((good η N).card : ℝ) / N) atTop (nhds 1) := by
  have h0 : Tendsto (fun N : ℕ => ((bad η N).card : ℝ) / N) atTop (nhds 0) := by
    rw [tendsto_order]
    refine ⟨fun a ha => Eventually.of_forall fun N => lt_of_lt_of_le ha (by positivity),
      fun a ha => ?_⟩
    filter_upwards [fibres_bad hηpos hητ hη' hsum H D (a / 2) (by positivity),
      eventually_ge_atTop 1] with N hN hN1
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
    rw [div_lt_iff₀ hNpos]
    have : a / 2 * N < a * N := by nlinarith
    linarith
  refine ⟨h0, ?_⟩
  have hgb : ∀ᶠ N : ℕ in atTop,
      1 - ((bad η N).card : ℝ) / N = ((good η N).card : ℝ) / N := by
    filter_upwards [eventually_ge_atTop 1] with N hN1
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
    have hc : ((good η N).card : ℝ) + (bad η N).card = N := by exact_mod_cast good_add_bad η N
    rw [eq_div_iff hNpos.ne', sub_mul, div_mul_cancel₀ _ hNpos.ne']
    linarith
  have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub h0
  rw [sub_zero] at h1
  exact h1.congr' hgb

/-- **Il caso del testo, η = 247/250, in forma di limite.** -/
theorem fibres_247 {z : ℕ → ℝ} {c τ η' : ℝ} (hτ : 247 / 250 < τ) (hη' : 0 < η')
    (hsum : τ + η' < 1) (H : AlmostSupply z c) (D : InnerSupply z c τ η') :
    Tendsto (fun N : ℕ => ((good (247 / 250) N).card : ℝ) / N) atTop (nhds 1) :=
  (fibres_limit (by norm_num) hτ hη' hsum H D).2


#print axioms fibres_247
end Korselt.Almost.Densita
namespace Korselt.Almost
open Finset Filter Real
noncomputable section
theorem density_from_fibres (grh : Ipotesi.GRH) {θ c : ℝ} (hc : 0 < c)
    (ht : 0 < θ) (hlt : θ < 1 / 2) (H : AlmostSupply (level θ) c) :
    Tendsto (fun N : ℕ => ((Densita.good (247 / 250) N).card : ℝ) / N) atTop (nhds 1) :=
  Densita.fibres_247 (τ:=99/100) (η':=1/200) (by norm_num) (by norm_num)
    (by norm_num) H (inner_grh hc grh ht hlt (by linarith) (by norm_num) (by norm_num))

#print axioms density_from_fibres
#check @density_from_fibres
end
end Korselt.Almost
