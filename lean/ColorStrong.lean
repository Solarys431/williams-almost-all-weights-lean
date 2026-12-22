module

public import FiniteCRT

@[expose] public section
namespace Korselt.Almost
open Finset
set_option autoImplicit false
/- Reused from ColorazioneSegni (our earlier Williams project). -/
theorem colorazione_segni {ι : Type*} (P : Finset ι) (Mi Pl : ι → Finset ℕ) (w : ℕ)
    (hdis : ∀ p ∈ P, Disjoint (Mi p) (Pl p))
    (hw : ∀ p ∈ P, (Mi p).card + (Pl p).card ≤ w) :
    ∃ T : Finset ℕ,
      P.card ≤ 2 ^ w * (P.filter (fun p => Pl p ⊆ T ∧ Disjoint (Mi p) T)).card := by
  classical
  obtain ⟨L, hL⟩ : ∃ L : Finset ℕ, ∀ p ∈ P, Mi p ⊆ L ∧ Pl p ⊆ L :=
    ⟨P.biUnion (fun p => Mi p ∪ Pl p), fun p hp =>
      ⟨fun x hx => Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_union_left _ hx⟩,
        fun x hx => Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_union_right _ hx⟩⟩⟩
  -- ogni p è compatibile con almeno 2^|L| / 2^w sottoinsiemi di L
  have hp : ∀ p ∈ P, 2 ^ L.card ≤
      2 ^ w * (L.powerset.filter (fun T => Pl p ⊆ T ∧ Disjoint (Mi p) T)).card := by
    intro p hpP
    obtain ⟨hMi, hPl⟩ := hL p hpP
    have hPl' : Pl p ⊆ L \ Mi p := by
      intro x hx
      exact Finset.mem_sdiff.mpr
        ⟨hPl hx, fun hxM => Finset.disjoint_left.mp (hdis p hpP) hxM hx⟩
    have hsub : Finset.Icc (Pl p) (L \ Mi p) ⊆
        L.powerset.filter (fun T => Pl p ⊆ T ∧ Disjoint (Mi p) T) := by
      intro T hT
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hT
      refine Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (h2.trans Finset.sdiff_subset), h1, ?_⟩
      rw [Finset.disjoint_left]
      intro x hxM hxT
      exact (Finset.mem_sdiff.mp (h2 hxT)).2 hxM
    have hcard := Finset.card_Icc_finset hPl'
    have h1 : (L \ Mi p).card + (Mi p).card = L.card := Finset.card_sdiff_add_card_eq_card hMi
    have h2 : (Pl p).card ≤ (L \ Mi p).card := Finset.card_le_card hPl'
    have h3 := hw p hpP
    calc 2 ^ L.card
        = 2 ^ ((Mi p).card + (Pl p).card) * 2 ^ ((L \ Mi p).card - (Pl p).card) := by
          rw [← pow_add]
          congr 1
          omega
      _ ≤ 2 ^ w * 2 ^ ((L \ Mi p).card - (Pl p).card) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) h3)
      _ = 2 ^ w * (Finset.Icc (Pl p) (L \ Mi p)).card := by rw [hcard]
      _ ≤ 2 ^ w * (L.powerset.filter (fun T => Pl p ⊆ T ∧ Disjoint (Mi p) T)).card :=
          Nat.mul_le_mul_left _ (Finset.card_le_card hsub)
  -- doppio conteggio
  have hswap : ∑ T ∈ L.powerset, (P.filter (fun p => Pl p ⊆ T ∧ Disjoint (Mi p) T)).card =
      ∑ p ∈ P, (L.powerset.filter (fun T => Pl p ⊆ T ∧ Disjoint (Mi p) T)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hlow : P.card * 2 ^ L.card ≤
      2 ^ w * ∑ p ∈ P, (L.powerset.filter (fun T => Pl p ⊆ T ∧ Disjoint (Mi p) T)).card := by
    rw [Finset.mul_sum]
    calc P.card * 2 ^ L.card = ∑ _p ∈ P, 2 ^ L.card := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ p ∈ P, 2 ^ w * (L.powerset.filter (fun T => Pl p ⊆ T ∧ Disjoint (Mi p) T)).card :=
          Finset.sum_le_sum hp
  -- la colorazione migliore
  obtain ⟨T, -, hTmax⟩ := Finset.exists_max_image L.powerset
    (fun T => (P.filter (fun p => Pl p ⊆ T ∧ Disjoint (Mi p) T)).card)
    ⟨∅, Finset.empty_mem_powerset L⟩
  have hup : ∑ T' ∈ L.powerset, (P.filter (fun p => Pl p ⊆ T' ∧ Disjoint (Mi p) T')).card ≤
      2 ^ L.card * (P.filter (fun p => Pl p ⊆ T ∧ Disjoint (Mi p) T)).card := by
    calc ∑ T' ∈ L.powerset, (P.filter (fun p => Pl p ⊆ T' ∧ Disjoint (Mi p) T')).card
        ≤ ∑ _T' ∈ L.powerset, (P.filter (fun p => Pl p ⊆ T ∧ Disjoint (Mi p) T)).card :=
          Finset.sum_le_sum hTmax
      _ = 2 ^ L.card * (P.filter (fun p => Pl p ⊆ T ∧ Disjoint (Mi p) T)).card := by
          rw [Finset.sum_const, smul_eq_mul, Finset.card_powerset]
  refine ⟨T, ?_⟩
  have hfin : P.card * 2 ^ L.card ≤
      (2 ^ w * (P.filter (fun p => Pl p ⊆ T ∧ Disjoint (Mi p) T)).card) * 2 ^ L.card := by
    calc P.card * 2 ^ L.card
        ≤ 2 ^ w * ∑ p ∈ P, (L.powerset.filter (fun T => Pl p ⊆ T ∧ Disjoint (Mi p) T)).card := hlow
      _ = 2 ^ w * ∑ T' ∈ L.powerset, (P.filter (fun p => Pl p ⊆ T' ∧ Disjoint (Mi p) T')).card := by
          rw [hswap]
      _ ≤ 2 ^ w * (2 ^ L.card * (P.filter (fun p => Pl p ⊆ T ∧ Disjoint (Mi p) T)).card) :=
          Nat.mul_le_mul_left _ hup
      _ = (2 ^ w * (P.filter (fun p => Pl p ⊆ T ∧ Disjoint (Mi p) T)).card) * 2 ^ L.card := by ring
  exact Nat.le_of_mul_le_mul_right hfin (by positivity)


theorem signed_subset {a : ℕ} (ha : 0 < a) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ a < p) (w : ℕ)
    (hw : ∀ p ∈ P, (p-a).primeFactors.card + (p+a).primeFactors.card ≤ w) :
    ∃ S ⊆ P, P.card ≤ 2^w * S.card ∧
      ∀ p ∈ S, ∀ q ∈ S, ∀ t : ℕ, t.Prime → t ≠ 2 → t ∣ p-a → ¬ t ∣ q+a := by
  obtain ⟨T, hT⟩ := colorazione_segni P (fun p => (p - a).primeFactors.erase 2)
    (fun p => (p + a).primeFactors.erase 2) w
    (by
      intro p hp
      obtain ⟨hpp, hpa⟩ := hP p hp
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨hx2', hxm⟩ := Finset.mem_erase.mp hx1
      obtain ⟨-, hxp⟩ := Finset.mem_erase.mp hx2
      obtain ⟨hxpr, hxd1, -⟩ := Nat.mem_primeFactors.mp hxm
      obtain ⟨-, hxd2, -⟩ := Nat.mem_primeFactors.mp hxp
      -- x divide (p + a) + (p − a) = 2p
      have h2p : x ∣ 2 * p := by
        have e : 2 * p = (p + a) + (p - a) := by omega
        rw [e]
        exact dvd_add hxd2 hxd1
      rcases (Nat.Prime.dvd_mul hxpr).mp h2p with h | h
      · exact hx2' ((Nat.prime_dvd_prime_iff_eq hxpr Nat.prime_two).mp h)
      · have hxeq : x = p := (Nat.prime_dvd_prime_iff_eq hxpr hpp).mp h
        rw [hxeq] at hxd1
        have hle := Nat.le_of_dvd (by omega) hxd1
        omega)
    (by
      intro p hp
      exact le_trans (Nat.add_le_add (Finset.card_erase_le) (Finset.card_erase_le)) (hw p hp))
  refine ⟨_,filter_subset _ _,hT,?_⟩
  intro p hp q hq t ht h2 hd he
  have ha1 := (hP p (mem_filter.mp hp).1).2
  have ha2 := (hP q (mem_filter.mp hq).1).2
  exact disjoint_left.mp (mem_filter.mp hp).2.2
    (mem_erase.mpr ⟨h2,Nat.mem_primeFactors.mpr ⟨ht,hd,by omega⟩⟩)
    ((mem_filter.mp hq).2.1 (mem_erase.mpr ⟨h2,Nat.mem_primeFactors.mpr ⟨ht,he,by omega⟩⟩))

#print axioms signed_subset
end Korselt.Almost
