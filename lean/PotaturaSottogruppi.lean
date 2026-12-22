module

public import Mathlib

@[expose] public section

set_option autoImplicit false

/-!
# Pruning: la potatura per sottogruppi (seconda metà del Lemma prune, §4)

Modello finito. `Γ` è il gruppo dei caratteri di `G = (ℤ/M)^× × ℤ/2`, scritto additivamente; per ogni primo `p`,
`e p : Γ →+ ℝ/ℤ` dà la fase `t_{ψ,p}` di `ψ(b_p)`. Per `T` finito:

* `dist T ψ = ∑_{p∈T} ‖t_{ψ,p}‖`, la distanza totale (`d_T(ψ) = dist / |T|`);
* `ann T = {ψ : t_{ψ,p} = 0 ∀ p ∈ T}`, i caratteri banali su `D_T` (`#ann T = [G : D_T]`);
* `quasi r T = {ψ : dist T ψ ≤ r|T|}`, i caratteri quasi banali (`#quasi = |U_T|·[G : D_T]`).

**Premessa finita (unica):** per ogni `T ⊆ P` con `|T| ≥ N/2`, `#quasi r T ≤ K`. Contiene sia gli annullatori
(`ann ⊆ quasi`) sia i quasi banali; è ciò che dà `Incroci.prune_prima` con la lista di tutti i quasi banali.

**Teorema (`potatura`):** se `6r(⌊log₂ K⌋ + 1) ≤ 1/2`, esiste `T ⊆ P` con `|T| ≥ N/2`, `#ann T ≤ K`, senza sottogruppi
quasi banali non banali su `D_T`, e con `dist T ψ > (r/K)|T|` per ogni `ψ` non banale su `D_T`.

Passi:
* `media_hom`: un omomorfismo non banale `H →+ ℝ/ℤ` ha `∑ ‖f‖ ≥ |H|/6` (c'è un valore con `‖·‖ ≥ 1/3`, poi si
  accoppia `x` con `x + x₀`); la costante del testo è `2/9`, qui `1/6`, quindi `6r` invece di `5r`;
* `passo`: togliere i primi su cui un sottogruppo quasi banale `H ⊄ ann T` non è banale costa `≤ 6r|T|`, e
  `doppio_ann`: `#ann` almeno raddoppia;
* `potatura`: argomento estremale invece dell'iterazione, con `T` che massimizza `#ann` fra quelli raggiunti in
  `s ≤ ⌊log₂ K⌋ + 1` passi;
* `finale`: senza sottogruppi quasi banali, `dist ≤ (r/K)|T|` darebbe `0, ψ, …, Kψ` tutti quasi banali; per i
  cassetti `ψ` ha ordine `≤ K` e `⟨ψ⟩` sarebbe un sottogruppo quasi banale.

Opus 5.5, 22 dicembre 2026.
-/

noncomputable section
namespace Korselt.Almost.Sottogruppi

open Finset
open scoped Classical

/-- Il cerchio `ℝ/ℤ`, con `‖x‖` = distanza dall'intero più vicino. -/
abbrev Cerchio := AddCircle (1 : ℝ)

/-! ## Il cerchio -/

theorem rappresentante (y : Cerchio) : ∃ u : ℝ, (u : Cerchio) = y ∧ ‖y‖ = |u| := by
  obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective y
  refine ⟨v - round v, ?_, ?_⟩
  · show ((v - round v : ℝ) : Cerchio) = (v : Cerchio)
    rw [eq_comm, ← sub_eq_zero, ← QuotientAddGroup.mk_sub, AddCircle.coe_eq_zero_iff]
    exact ⟨round v, by simp⟩
  · have h := AddCircle.norm_eq (1 : ℝ) (x := v)
    simpa using h

theorem doppio (y : Cerchio) :
    min (2 * ‖y‖) (1 - 2 * ‖y‖) ≤ ‖(2 : ℕ) • y‖ := by
  obtain ⟨u, rfl, hu⟩ := rappresentante y
  rw [hu, ← AddCircle.coe_nsmul, AddCircle.norm_eq]
  simp only [inv_one, one_mul, mul_one, nsmul_eq_mul, Nat.cast_ofNat]
  rcases eq_or_ne (round (2 * u)) 0 with h0 | h0
  · rw [h0, Int.cast_zero, sub_zero, abs_mul, abs_two]
    exact min_le_left _ _
  · have h1 : (1 : ℝ) ≤ |((round (2 * u) : ℤ) : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs h0
    have h2 := abs_sub_abs_le_abs_sub ((round (2 * u) : ℤ) : ℝ) (2 * u)
    rw [abs_sub_comm, abs_mul, abs_two] at h2
    exact (min_le_right _ _).trans (by linarith)

/-- In un'immagine finita non banale c'è un valore di norma `≥ 1/3`, ed è il massimo. -/
theorem terzo {H : Type*} [AddCommGroup H] [Fintype H] (f : H →+ Cerchio) (h : ∃ x, f x ≠ 0) :
    ∃ x₀, 1 / 3 ≤ ‖f x₀‖ ∧ ∀ x, ‖f x‖ ≤ ‖f x₀‖ := by
  obtain ⟨x₀, -, hmax⟩ := Finset.exists_max_image univ (fun x => ‖f x‖) univ_nonempty
  refine ⟨x₀, ?_, fun x => hmax x (mem_univ x)⟩
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨x₁, hx₁⟩ := h
  have hpos : 0 < ‖f x₀‖ := lt_of_lt_of_le (norm_pos_iff.mpr hx₁) (hmax x₁ (mem_univ _))
  have hd := doppio (f x₀)
  have hm2 := hmax ((2 : ℕ) • x₀) (mem_univ _)
  rw [map_nsmul] at hm2
  have : ‖f x₀‖ < min (2 * ‖f x₀‖) (1 - 2 * ‖f x₀‖) := lt_min (by linarith) (by linarith)
  linarith

/-- **Media.** Un omomorfismo non banale `f : H →+ ℝ/ℤ` ha `∑_x ‖f x‖ ≥ |H|/6`. -/
theorem media_hom {H : Type*} [AddCommGroup H] [Fintype H] (f : H →+ Cerchio) (h : ∃ x, f x ≠ 0) :
    (Fintype.card H : ℝ) / 6 ≤ ∑ x, ‖f x‖ := by
  obtain ⟨x₀, h13, -⟩ := terzo f h
  have hshift : ∑ x, ‖f (x + x₀)‖ = ∑ x, ‖f x‖ :=
    Fintype.sum_equiv (Equiv.addRight x₀) _ _ (fun x => rfl)
  have htri : ∀ x, ‖f x₀‖ ≤ ‖f (x + x₀)‖ + ‖f x‖ := by
    intro x
    have e : f x₀ = f (x + x₀) - f x := by
      rw [map_add]
      abel
    rw [e]
    exact norm_sub_le _ _
  have hsum : (Fintype.card H : ℝ) * ‖f x₀‖ ≤ 2 * ∑ x, ‖f x‖ := by
    have := Finset.sum_le_sum (s := univ) (fun x _ => htri x)
    rw [sum_const, card_univ, nsmul_eq_mul, sum_add_distrib, hshift] at this
    linarith
  have hc : (0 : ℝ) ≤ Fintype.card H := Nat.cast_nonneg _
  nlinarith

/-! ## Il modello -/

variable {Γ : Type*} [AddCommGroup Γ] [Fintype Γ] (e : ℕ → Γ →+ Cerchio)

/-- La distanza totale di `ψ` da `1` su `T`. -/
def dist (T : Finset ℕ) (ψ : Γ) : ℝ := ∑ p ∈ T, ‖e p ψ‖

/-- I caratteri banali su `D_T`. -/
def ann (T : Finset ℕ) : AddSubgroup Γ := ⨅ p ∈ T, (e p).ker

/-- I caratteri quasi banali su `T`. -/
def quasi (r : ℝ) (T : Finset ℕ) : Finset Γ := univ.filter (fun ψ => dist e T ψ ≤ r * T.card)

omit [Fintype Γ] in
theorem mem_ann {T : Finset ℕ} {ψ : Γ} : ψ ∈ ann e T ↔ ∀ p ∈ T, e p ψ = 0 := by
  simp [ann, AddSubgroup.mem_iInf, AddMonoidHom.mem_ker]

omit [Fintype Γ] in
theorem ann_anti {T T' : Finset ℕ} (h : T' ⊆ T) : ann e T ≤ ann e T' := fun _ hψ =>
  (mem_ann e).mpr fun p hp => (mem_ann e).mp hψ p (h hp)

omit [Fintype Γ] in
theorem dist_nonneg (T : Finset ℕ) (ψ : Γ) : 0 ≤ dist e T ψ :=
  sum_nonneg fun _ _ => norm_nonneg _

theorem ann_quasi {r : ℝ} (hr : 0 ≤ r) {T : Finset ℕ} {ψ : Γ} (h : ψ ∈ ann e T) :
    ψ ∈ quasi e r T := by
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  have : dist e T ψ = 0 := by
    unfold dist
    refine sum_eq_zero fun p hp => ?_
    rw [(mem_ann e).mp h p hp, norm_zero]
  rw [this]
  positivity

theorem card_ann_le {r : ℝ} (hr : 0 ≤ r) {T : Finset ℕ} {K : ℕ} (hK : (quasi e r T).card ≤ K) :
    Nat.card (ann e T) ≤ K := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine le_trans (card_le_card fun ψ hψ => ?_) hK
  exact ann_quasi e hr (mem_filter.mp hψ).2

omit [Fintype Γ] in
theorem dist_nsmul (T : Finset ℕ) (ψ : Γ) (j : ℕ) : dist e T (j • ψ) ≤ j * dist e T ψ := by
  unfold dist
  rw [mul_sum]
  refine sum_le_sum fun p _ => ?_
  rw [map_nsmul]
  exact norm_nsmul_le

/-! ## Un passo della potatura -/

/-- **Il costo di un passo.** Se tutto il sottogruppo `H` è quasi banale su `T`, togliere i primi su cui `H`
non è banale costa al più `6r|T|`. -/
theorem passo (r : ℝ) (T : Finset ℕ) (H : AddSubgroup Γ) (hH : ∀ ψ ∈ H, ψ ∈ quasi e r T) :
    (T.card : ℝ) - (T.filter (fun p => ∀ ψ ∈ H, e p ψ = 0)).card ≤ 6 * r * T.card := by
  set R := T.filter (fun p => ¬ ∀ ψ ∈ H, e p ψ = 0) with hR
  have hcard : ((T.filter (fun p => ∀ ψ ∈ H, e p ψ = 0)).card : ℝ) + R.card = T.card := by
    exact_mod_cast card_filter_add_card_filter_not (s := T) (fun p => ∀ ψ ∈ H, e p ψ = 0)
  have hHpos : (0 : ℝ) < Fintype.card H := by exact_mod_cast Fintype.card_pos
  -- ogni primo tolto pesa almeno |H|/6
  have hlow : ∀ p ∈ R, (Fintype.card H : ℝ) / 6 ≤ ∑ x : H, ‖e p x‖ := by
    intro p hp
    have hnt := (mem_filter.mp hp).2
    push Not at hnt
    obtain ⟨ψ, hψ, hne⟩ := hnt
    exact media_hom ((e p).comp H.subtype) ⟨⟨ψ, hψ⟩, hne⟩
  -- la massa totale è al più |H|·r|T|
  have hup : ∑ x : H, dist e T x ≤ (Fintype.card H : ℝ) * (r * T.card) := by
    calc ∑ x : H, dist e T x ≤ ∑ _x : H, r * (T.card : ℝ) :=
          sum_le_sum fun x _ => (mem_filter.mp (hH x x.2)).2
      _ = (Fintype.card H : ℝ) * (r * T.card) := by rw [sum_const, card_univ, nsmul_eq_mul]
  have hmid : (R.card : ℝ) * ((Fintype.card H : ℝ) / 6) ≤ ∑ x : H, dist e T x := by
    calc (R.card : ℝ) * ((Fintype.card H : ℝ) / 6) = ∑ _p ∈ R, (Fintype.card H : ℝ) / 6 := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ R, ∑ x : H, ‖e p x‖ := sum_le_sum hlow
      _ ≤ ∑ p ∈ T, ∑ x : H, ‖e p x‖ :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ =>
            sum_nonneg fun _ _ => norm_nonneg _
      _ = ∑ x : H, dist e T x := by
          unfold dist
          exact sum_comm
  have hRle : (R.card : ℝ) ≤ 6 * r * T.card := by
    have h := hmid.trans hup
    have h' : (Fintype.card H : ℝ) * (R.card : ℝ) ≤ (Fintype.card H : ℝ) * (6 * r * T.card) := by
      nlinarith
    exact le_of_mul_le_mul_left h' hHpos
  linarith

/-- **L'indice raddoppia.** Se `H ⊄ ann T`, gli annullatori del `T` potato sono almeno il doppio. -/
theorem doppio_ann (T : Finset ℕ) (H : AddSubgroup Γ) (hH : ¬ H ≤ ann e T) :
    2 * Nat.card (ann e T) ≤ Nat.card (ann e (T.filter (fun p => ∀ ψ ∈ H, e p ψ = 0))) := by
  set T' := T.filter (fun p => ∀ ψ ∈ H, e p ψ = 0)
  have hle : ann e T ≤ ann e T' := ann_anti e (filter_subset _ _)
  have hlt : ann e T < ann e T' := by
    refine lt_of_le_of_ne hle fun heq => hH fun ψ hψ => ?_
    rw [heq]
    exact (mem_ann e).mpr fun p hp => (mem_filter.mp hp).2 ψ hψ
  obtain ⟨m, hm⟩ := AddSubgroup.card_dvd_of_le hle
  have hc := AddSubgroup.card_lt_of_lt hlt
  have hpos : 0 < Nat.card (ann e T) := Nat.card_pos
  have hm2 : 2 ≤ m := by
    by_contra h
    rw [not_le] at h
    interval_cases m <;> omega
  rw [hm]
  nlinarith

/-! ## La fine -/

/-- **Senza sottogruppi quasi banali le distanze sono grandi.** -/
theorem finale (r : ℝ) (hr : 0 ≤ r) (T : Finset ℕ) (K : ℕ) (hK0 : 0 < K)
    (hK : (quasi e r T).card ≤ K)
    (hns : ∀ H : AddSubgroup Γ, (∀ ψ ∈ H, ψ ∈ quasi e r T) → H ≤ ann e T) :
    ∀ ψ, ψ ∉ ann e T → r / K * T.card < dist e T ψ := by
  intro ψ hψ
  by_contra hle
  rw [not_lt] at hle
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK0
  have hbase : 0 ≤ r / K * T.card := by positivity
  have hmult : ∀ j ∈ range (K + 1), j • ψ ∈ quasi e r T := by
    intro j hj
    have hjK : (j : ℝ) ≤ K := by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hj)
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    calc dist e T (j • ψ) ≤ j * dist e T ψ := dist_nsmul e T ψ j
      _ ≤ j * (r / K * T.card) := mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _)
      _ ≤ K * (r / K * T.card) := mul_le_mul_of_nonneg_right hjK hbase
      _ = r * T.card := by field_simp
  -- due multipli fra 0·ψ, …, K·ψ coincidono
  have hlt : (quasi e r T).card < (range (K + 1)).card := by
    rw [card_range]
    omega
  obtain ⟨a, ha, b, hb, hab, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt
    (f := fun j => j • ψ) (fun j hj => mem_coe.mpr (hmult j (mem_coe.mp hj)))
  have ha' := mem_range.mp ha
  have hb' := mem_range.mp hb
  have hn : ∃ n, 0 < n ∧ n ≤ K ∧ n • ψ = 0 := by
    rcases lt_or_gt_of_ne hab with h | h
    · refine ⟨b - a, by omega, by omega, ?_⟩
      have h2 : (b - a) • ψ + a • ψ = 0 + a • ψ := by
        rw [← add_nsmul, Nat.sub_add_cancel h.le, heq, zero_add]
      exact add_right_cancel h2
    · refine ⟨a - b, by omega, by omega, ?_⟩
      have h2 : (a - b) • ψ + b • ψ = 0 + b • ψ := by
        rw [← add_nsmul, Nat.sub_add_cancel h.le, heq, zero_add]
      exact add_right_cancel h2
  obtain ⟨n, hn0, hnK, hn⟩ := hn
  have hord : addOrderOf ψ ≤ K := (addOrderOf_le_of_nsmul_eq_zero hn0 hn).trans hnK
  -- il sottogruppo ciclico generato da ψ è quasi banale
  have hsub : ∀ φ ∈ AddSubgroup.zmultiples ψ, φ ∈ quasi e r T := by
    intro φ hφ
    rw [mem_zmultiples_iff_mem_range_addOrderOf, mem_image] at hφ
    obtain ⟨k, hk, rfl⟩ := hφ
    exact hmult k (mem_range.mpr (by have := mem_range.mp hk; omega))
  exact hψ (hns _ hsub (AddSubgroup.mem_zmultiples ψ))

/-! ## La potatura -/

/-- **La potatura per sottogruppi.** Famiglia di partenza `P` di cardinalità `N`. Premessa finita: per ogni
`T ⊆ P` con `N ≤ 2|T|`, al più `K` caratteri quasi banali (annullatori compresi). Se `6r(⌊log₂ K⌋ + 1) ≤ 1/2`,
esiste `T ⊆ P` con `N ≤ 2|T|`, `#ann T ≤ K`, nessun sottogruppo quasi banale non banale su `D_T`, e
`dist T ψ > (r/K)|T|` per ogni `ψ` non banale su `D_T`. -/
theorem potatura (P : Finset ℕ) (r : ℝ) (hr0 : 0 ≤ r) (K : ℕ)
    (hQ : ∀ T ⊆ P, (P.card : ℝ) ≤ 2 * T.card → (quasi e r T).card ≤ K)
    (hr : 6 * r * ((Nat.log 2 K : ℕ) + 1 : ℝ) ≤ 1 / 2) :
    ∃ T ⊆ P, (P.card : ℝ) ≤ 2 * T.card ∧ Nat.card (ann e T) ≤ K ∧ (quasi e r T).card ≤ K ∧
      (∀ H : AddSubgroup Γ, (∀ ψ ∈ H, ψ ∈ quasi e r T) → H ≤ ann e T) ∧
      ∀ ψ, ψ ∉ ann e T → r / K * T.card < dist e T ψ := by
  set S0 := Nat.log 2 K + 1 with hS0
  let good : Finset ℕ → Prop := fun T => ∃ s : ℕ, s ≤ S0 ∧ 2 ^ s ≤ Nat.card (ann e T) ∧
    (P.card : ℝ) * (1 - 6 * r * s) ≤ T.card
  set F := P.powerset.filter good with hF
  have hPF : P ∈ F := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (subset_refl _), 0, by omega, ?_, ?_⟩
    · rw [pow_zero]
      exact Nat.card_pos
    · simp
  obtain ⟨T, hTF, hmax⟩ := F.exists_max_image (fun T => Nat.card (ann e T)) ⟨P, hPF⟩
  obtain ⟨hTP', s, hs, hpow, hsize⟩ := mem_filter.mp hTF
  have hTP : T ⊆ P := mem_powerset.mp hTP'
  have hsR : (s : ℝ) ≤ (Nat.log 2 K : ℕ) + 1 := by exact_mod_cast hs
  have hPc : (0 : ℝ) ≤ P.card := Nat.cast_nonneg _
  have hhalf : (P.card : ℝ) ≤ 2 * T.card := by
    have h6 : 6 * r * s ≤ 1 / 2 := le_trans (mul_le_mul_of_nonneg_left hsR (by positivity)) hr
    nlinarith
  have hQT := hQ T hTP hhalf
  have hannK : Nat.card (ann e T) ≤ K := card_ann_le e hr0 hQT
  have hns : ∀ H : AddSubgroup Γ, (∀ ψ ∈ H, ψ ∈ quasi e r T) → H ≤ ann e T := by
    intro H hH
    by_contra hnot
    set T' := T.filter (fun p => ∀ ψ ∈ H, e p ψ = 0) with hT'
    have h1 := passo e r T H hH
    have h2 := doppio_ann e T H hnot
    rw [← hT'] at h1 h2
    have hsK : s ≤ Nat.log 2 K := Nat.le_log_of_pow_le one_lt_two (hpow.trans hannK)
    have hTc : (T.card : ℝ) ≤ P.card := by exact_mod_cast card_le_card hTP
    have hT'F : T' ∈ F := by
      refine mem_filter.mpr ⟨mem_powerset.mpr ((filter_subset _ _).trans hTP), s + 1, by omega, ?_, ?_⟩
      · rw [pow_succ]
        omega
      · push_cast
        nlinarith
    have hm := hmax T' hT'F
    have hpos : 0 < Nat.card (ann e T) := Nat.card_pos
    omega
  have hK0 : 0 < K := by
    have h0 : (0 : Γ) ∈ quasi e r T := ann_quasi e hr0 (zero_mem _)
    have : 0 < (quasi e r T).card := card_pos.mpr ⟨0, h0⟩
    omega
  exact ⟨T, hTP, hhalf, hannK, hQT, hns, finale e r hr0 T K hK0 hQT hns⟩

end Korselt.Almost.Sottogruppi

#print axioms Korselt.Almost.Sottogruppi.potatura
