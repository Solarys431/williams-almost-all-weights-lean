module

public import SpectralWindow

@[expose] public section

set_option autoImplicit false

/-!
# Il corollario di densità di P2 0.6 (§1), dedotto dal conteggio a scala dei pesi

Ipotesi: SOLO quelle di `Korselt.Almost.spectral_sandwich`, cioè `Model z c` e `SpectralSupply z c τ η'`,
attraverso `lower_from_spectrum`. Nessun assioma nuovo.

Con `Good η a` = «esistono più di `2^⌊a^η⌋` interi `n` con `Strong a n` (Williams di peso `a`, condizione rafforzata,
numero dispari di fattori) e `ω(n) ≥ a^η`», per `0 < η < τ`, `η' > 0`, `τ + η' < 1`:

    ∀ ε > 0, definitivamente in N, #{1 ≤ a ≤ N : ¬ Good η a} ≤ ε·N,

cioè i pesi buoni hanno densità naturale uno (`densita_limite`: #bad/N → 0 e #good/N → 1).
Il caso del testo è η = 247/250 (`densita_247`).

Passi: (1) a ogni scala Y = scale τ X, per a nell'insieme buono G di `lower_from_spectrum`, valgono
log X ≥ Y^τ, 2^(Y^η) < X^(1−τ−η') e Y^η ≤ low + 1, quindi a è buono; (2) scale(X+1) ≤ K·scale(X) definitivamente,
con K = 2·2^(1/τ), quindi per ogni N grande c'è una scala in [N, K·N]; (3) gli eccezionali fino a N sono al più
(ε/K)·K·N, perché il loro insieme cresce con N.

Opus 5.5, 22 dicembre 2026.
-/

noncomputable section
namespace Korselt.Almost.Densita

open Finset Filter Real Korselt.Almost

/-- Il peso `a` ammette più di `2^⌊a^η⌋` interi `Strong` con almeno `a^η` fattori primi distinti. -/
def Good (η : ℝ) (a : ℕ) : Prop :=
  ∃ V : Finset ℕ, ((2 : ℕ) : ℝ) ^ ⌊(a : ℝ) ^ η⌋₊ < V.card ∧
    ∀ n ∈ V, Strong a n ∧ (a : ℝ) ^ η ≤ n.primeFactors.card

open scoped Classical in
/-- I pesi `1 ≤ a ≤ N` che non sono buoni. -/
def bad (η : ℝ) (N : ℕ) : Finset ℕ := (Icc 1 N).filter (fun a => ¬ Good η a)

theorem bad_mono {η : ℝ} {N M : ℕ} (h : N ≤ M) : bad η N ⊆ bad η M := by
  intro a ha
  simp only [bad, mem_filter, mem_Icc] at ha ⊢
  exact ⟨⟨ha.1.1, le_trans ha.1.2 h⟩, ha.2⟩

/-- `C·Y^η < κ·Y^τ` definitivamente, se `η < τ`. -/
theorem esponente_vince {η τ C κ : ℝ} (hητ : η < τ) (hκ : 0 < κ) :
    ∀ᶠ Y : ℕ in atTop, C * (Y : ℝ) ^ η < κ * (Y : ℝ) ^ τ := by
  have ht : Tendsto (fun Y : ℕ => (Y : ℝ) ^ (τ - η)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_gt_atTop (C / κ), eventually_ge_atTop 1] with Y hY hY1
  have hYpos : (0 : ℝ) < Y := by exact_mod_cast hY1
  have hsplit : (Y : ℝ) ^ τ = (Y : ℝ) ^ η * (Y : ℝ) ^ (τ - η) := by
    rw [← Real.rpow_add hYpos]
    congr 1
    ring
  have hpos : 0 < (Y : ℝ) ^ η := Real.rpow_pos_of_pos hYpos _
  have h2 : C < κ * (Y : ℝ) ^ (τ - η) := by
    have := (div_lt_iff₀ hκ).mp hY
    linarith
  rw [hsplit]
  calc C * (Y : ℝ) ^ η = (Y : ℝ) ^ η * C := by ring
    _ < (Y : ℝ) ^ η * (κ * (Y : ℝ) ^ (τ - η)) := mul_lt_mul_of_pos_left h2 hpos
    _ = κ * ((Y : ℝ) ^ η * (Y : ℝ) ^ (τ - η)) := by ring

/-- `Y^η ≤ low τ Y + 1` definitivamente, se `η < τ`. -/
theorem low_grande {η τ : ℝ} (hητ : η < τ) :
    ∀ᶠ Y : ℕ in atTop, (Y : ℝ) ^ η ≤ (low τ Y : ℝ) + 1 := by
  have hlog : Tendsto (fun Y : ℕ => Real.log Y) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [esponente_vince (C := 1) (κ := 1 / 2) hητ (by norm_num),
    hlog.eventually_ge_atTop 2, eventually_ge_atTop 1] with Y h1 h2 hY1
  have hYpos : (0 : ℝ) < Y := by exact_mod_cast hY1
  have hz := Nat.lt_floor_add_one ((1 - 1 / Real.log Y) * (Y : ℝ) ^ τ)
  have hinv : 1 / Real.log Y ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h2
  have hYτ : 0 ≤ (Y : ℝ) ^ τ := Real.rpow_nonneg hYpos.le _
  have hhalf : 1 / 2 * (Y : ℝ) ^ τ ≤ (1 - 1 / Real.log Y) * (Y : ℝ) ^ τ :=
    mul_le_mul_of_nonneg_right (by linarith) hYτ
  show (Y : ℝ) ^ η ≤ ((⌊(1 - 1 / Real.log Y) * (Y : ℝ) ^ τ⌋₊ : ℕ) : ℝ) + 1
  linarith

/-- `scale τ X ^ τ ≤ log X` definitivamente, se `0 < τ ≤ 1`. -/
theorem scale_pow_le_log {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) :
    ∀ᶠ X : ℕ in atTop, ((scale τ X : ℕ) : ℝ) ^ τ ≤ Real.log X := by
  have hL : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hL2 : Tendsto (fun X : ℕ => Real.log (Real.log X)) atTop atTop :=
    Real.tendsto_log_atTop.comp hL
  filter_upwards [hL.eventually_gt_atTop 0, hL2.eventually_ge_atTop 1] with X h0 h1
  have hu : 0 < Omega22.uu τ X := by
    rw [Omega22.uu]
    exact div_pos (mul_pos hτ h0) (by linarith)
  have hYle : ((scale τ X : ℕ) : ℝ) ≤ Omega22.Y0 τ X := by
    show ((⌊Omega22.Y0 τ X⌋₊ : ℕ) : ℝ) ≤ Omega22.Y0 τ X
    exact Nat.floor_le (Real.rpow_nonneg hu.le _)
  calc ((scale τ X : ℕ) : ℝ) ^ τ ≤ Omega22.Y0 τ X ^ τ :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hYle hτ.le
    _ = Omega22.uu τ X := by rw [Omega22.Y0, one_div, Real.rpow_inv_rpow hu.le hτ.ne']
    _ ≤ Real.log X := by
        rw [Omega22.uu, div_le_iff₀ (by linarith)]
        nlinarith [mul_le_mul_of_nonneg_left h1 h0.le, mul_le_mul_of_nonneg_right hτ1 h0.le]

/-- La scala non salta: `scale τ (X+1) ≤ K·scale τ X` definitivamente, con `K = 2·2^(1/τ)`, per ogni `τ > 0`. -/
theorem scale_succ_le {τ : ℝ} (hτ : 0 < τ) :
    ∀ᶠ X : ℕ in atTop, (scale τ (X + 1) : ℝ) ≤ 2 * (2 : ℝ) ^ (1 / τ) * scale τ X := by
  have hsc : Tendsto (scale τ) atTop atTop := Omega22.scale_atTop hτ
  have hL : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hL2 : Tendsto (fun X : ℕ => Real.log (Real.log X)) atTop atTop :=
    Real.tendsto_log_atTop.comp hL
  filter_upwards [hL2.eventually_gt_atTop 0, hsc.eventually_ge_atTop 1, eventually_ge_atTop 2]
    with X hl2 hs1 hX2
  have hX : (2 : ℝ) ≤ X := by exact_mod_cast hX2
  have hlogX : 0 < Real.log X := Real.log_pos (by linarith)
  have hX1 : ((X + 1 : ℕ) : ℝ) = (X : ℝ) + 1 := by push_cast; ring
  have hsq : (X : ℝ) + 1 ≤ (X : ℝ) ^ 2 := by nlinarith
  have hlog1 : Real.log ((X + 1 : ℕ) : ℝ) ≤ 2 * Real.log X := by
    rw [hX1]
    calc Real.log ((X : ℝ) + 1) ≤ Real.log ((X : ℝ) ^ 2) := Real.log_le_log (by linarith) hsq
      _ = 2 * Real.log X := by rw [Real.log_pow]; push_cast; ring
  have hlogle : Real.log X ≤ Real.log ((X + 1 : ℕ) : ℝ) := by
    rw [hX1]
    exact Real.log_le_log (by linarith) (by linarith)
  have hl2le : Real.log (Real.log X) ≤ Real.log (Real.log ((X + 1 : ℕ) : ℝ)) :=
    Real.log_le_log hlogX hlogle
  have hu0 : 0 < Omega22.uu τ X := by
    rw [Omega22.uu]
    exact div_pos (mul_pos hτ hlogX) hl2
  have hu1 : 0 ≤ Omega22.uu τ (X + 1) := by
    rw [Omega22.uu]
    exact div_nonneg (mul_nonneg hτ.le (by linarith)) (by linarith)
  have huu : Omega22.uu τ (X + 1) ≤ 2 * Omega22.uu τ X := by
    rw [Omega22.uu, Omega22.uu]
    calc τ * Real.log ((X + 1 : ℕ) : ℝ) / Real.log (Real.log ((X + 1 : ℕ) : ℝ))
        ≤ τ * Real.log ((X + 1 : ℕ) : ℝ) / Real.log (Real.log X) :=
          div_le_div_of_nonneg_left (mul_nonneg hτ.le (by linarith)) hl2 hl2le
      _ ≤ τ * (2 * Real.log X) / Real.log (Real.log X) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog1 hτ.le) hl2.le
      _ = 2 * (τ * Real.log X / Real.log (Real.log X)) := by ring
  have hK : 0 < (2 : ℝ) ^ (1 / τ) := Real.rpow_pos_of_pos (by norm_num) _
  have hY0 : Omega22.Y0 τ (X + 1) ≤ (2 : ℝ) ^ (1 / τ) * Omega22.Y0 τ X := by
    rw [Omega22.Y0, Omega22.Y0]
    calc Omega22.uu τ (X + 1) ^ (1 / τ) ≤ (2 * Omega22.uu τ X) ^ (1 / τ) :=
          Real.rpow_le_rpow hu1 huu (by positivity)
      _ = (2 : ℝ) ^ (1 / τ) * Omega22.uu τ X ^ (1 / τ) := Real.mul_rpow (by norm_num) hu0.le
  have hsX : ((scale τ (X + 1) : ℕ) : ℝ) ≤ Omega22.Y0 τ (X + 1) := by
    show ((⌊Omega22.Y0 τ (X + 1)⌋₊ : ℕ) : ℝ) ≤ Omega22.Y0 τ (X + 1)
    exact Nat.floor_le (Real.rpow_nonneg hu1 _)
  have hfl : Omega22.Y0 τ X < ((scale τ X : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
  have hs1' : (1 : ℝ) ≤ scale τ X := by exact_mod_cast hs1
  have h2 : ((scale τ X : ℕ) : ℝ) + 1 ≤ 2 * scale τ X := by linarith
  calc (scale τ (X + 1) : ℝ) ≤ (2 : ℝ) ^ (1 / τ) * Omega22.Y0 τ X := hsX.trans hY0
    _ ≤ (2 : ℝ) ^ (1 / τ) * (2 * scale τ X) :=
        mul_le_mul_of_nonneg_left (hfl.le.trans h2) hK.le
    _ = 2 * (2 : ℝ) ^ (1 / τ) * scale τ X := by ring

/-- **Il corollario di densità.** Sotto `Model z c` e `SpectralSupply z c τ η'`, con `0 < η < τ`, `η' > 0` e
`τ + η' < 1`: per ogni `ε > 0`, definitivamente in `N`, `#{1 ≤ a ≤ N : ¬ Good η a} ≤ ε·N`. -/
theorem densita_uno {z : ℕ → ℝ} {c τ η η' : ℝ} (hηpos : 0 < η) (hητ : η < τ) (hη' : 0 < η')
    (hsum : τ + η' < 1) (H : Model z c) (D : SpectralSupply z c τ η') (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ((bad η N).card : ℝ) ≤ ε * N := by
  have hτ : 0 < τ := by linarith
  have hτ1 : τ ≤ 1 := by linarith
  set K : ℝ := 2 * (2 : ℝ) ^ (1 / τ) with hKdef
  have hK : 0 < K := by positivity
  have hκ : 0 < 1 - τ - η' := by linarith
  have hsc : Tendsto (scale τ) atTop atTop := Omega22.scale_atTop hτ
  have hfam := lower_from_spectrum H hsc D (ε / K) (by positivity)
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
        exact_mod_cast (hcap n hn).2.2.1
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

/-- **Il caso del testo, η = 247/250.** -/
theorem densita_247 {z : ℕ → ℝ} {c τ η' : ℝ} (hτ : 247 / 250 < τ) (hη' : 0 < η')
    (hsum : τ + η' < 1) (H : Model z c) (D : SpectralSupply z c τ η') (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ((bad (247 / 250) N).card : ℝ) ≤ ε * N :=
  densita_uno (by norm_num) hτ hη' hsum H D ε hε

open scoped Classical in
/-- I pesi buoni `1 ≤ a ≤ N`. -/
def good (η : ℝ) (N : ℕ) : Finset ℕ := (Icc 1 N).filter (fun a => Good η a)

theorem good_add_bad (η : ℝ) (N : ℕ) : (good η N).card + (bad η N).card = N := by
  classical
  simp only [good, bad]
  rw [card_filter_add_card_filter_not, Nat.card_Icc]
  omega

/-- **Densità naturale uno, in forma di limite.** -/
theorem densita_limite {z : ℕ → ℝ} {c τ η η' : ℝ} (hηpos : 0 < η) (hητ : η < τ) (hη' : 0 < η')
    (hsum : τ + η' < 1) (H : Model z c) (D : SpectralSupply z c τ η') :
    Tendsto (fun N : ℕ => ((bad η N).card : ℝ) / N) atTop (nhds 0) ∧
    Tendsto (fun N : ℕ => ((good η N).card : ℝ) / N) atTop (nhds 1) := by
  have h0 : Tendsto (fun N : ℕ => ((bad η N).card : ℝ) / N) atTop (nhds 0) := by
    rw [tendsto_order]
    refine ⟨fun a ha => Eventually.of_forall fun N => lt_of_lt_of_le ha (by positivity),
      fun a ha => ?_⟩
    filter_upwards [densita_uno hηpos hητ hη' hsum H D (a / 2) (by positivity),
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
theorem densita_247_limite {z : ℕ → ℝ} {c τ η' : ℝ} (hτ : 247 / 250 < τ) (hη' : 0 < η')
    (hsum : τ + η' < 1) (H : Model z c) (D : SpectralSupply z c τ η') :
    Tendsto (fun N : ℕ => ((good (247 / 250) N).card : ℝ) / N) atTop (nhds 1) :=
  (densita_limite (by norm_num) hτ hη' hsum H D).2

end Korselt.Almost.Densita

#print axioms Korselt.Almost.Densita.densita_247_limite
#print axioms Korselt.Almost.Densita.densita_limite
