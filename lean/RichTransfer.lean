module

public import RichOptions

@[expose] public section
noncomputable section
namespace Korselt.Almost
open Finset Filter Real
open scoped Classical
set_option autoImplicit false

def InnerRich (z : ℕ → ℝ) (c τ η : ℝ) : Prop :=
  ∀ᶠ X : ℕ in atTop, ∃ Q : ℕ → ℕ, Set.InjOn Q (↑(Icc 1 (scale τ X)) : Set ℕ) ∧
    ∀ a ∈ Icc 1 (scale τ X), Rich (scale τ X) a (z (scale τ X)) c →
      Nonempty (Spectral (scale τ X) a (Q a) X (exactLow τ (scale τ X)) (exactHigh τ (scale τ X))
        ((X:ℝ)^(1-τ-η)))


theorem sparse_choice (grh : Ipotesi.GRH) {θ τ η : ℝ} (ht : 0 < θ) (hlt : θ < 1 / 2)
    (hθ : θ < τ) (he : 0 < η) (hs : τ+η < 1) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ InnerRich (level θ) α τ η := by
  obtain ⟨α,ha,ha1,k,hk⟩ := sparse_exponents grh ht hlt hθ he hs
  have htau := ht.trans hθ
  have tl := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (Omega22.scale_atTop htau))
  refine ⟨α,ha,ha1,?_⟩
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

theorem lower_sparse {z : ℕ → ℝ} {c τ η : ℝ} (H : SparseFibre z c)
    (ht : Tendsto (scale τ) atTop atTop) (choices : InnerRich z c τ η)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∃ (G : Finset ℕ) (Q : ℕ → ℕ) (V : ℕ → Finset ℕ),
      G ⊆ Icc 1 (scale τ X) ∧ (((Icc 1 (scale τ X) \ G).card : ℝ) ≤ ε * scale τ X) ∧
      (↑G : Set ℕ).PairwiseDisjoint V ∧
      ∀ a ∈ G, (X:ℝ)^(1-τ-η) ≤ (V a).card ∧
        ∀ n ∈ V a, Capped (scale τ X) a (Q a) X (exactLow τ (scale τ X)) (exactHigh τ (scale τ X)) n := by
  filter_upwards [ht.eventually (H ε hε), choices] with X he hX
  let Y := scale τ X
  obtain ⟨Q,hQ,hD⟩ := hX
  let G := (Icc 1 Y).filter (fun a => Rich Y a (z Y) c)
  have sub : G ⊆ Icc 1 Y := filter_subset _ _
  have hall (a : ℕ) : ∃ V : Finset ℕ, a ∈ G → (X:ℝ)^(1-τ-η) ≤ V.card ∧
      ∀ n ∈ V, Capped Y a (Q a) X (exactLow τ Y) (exactHigh τ Y) n := by
    by_cases ha : a ∈ G
    · obtain ⟨D⟩ := hD a (sub ha) (mem_filter.mp ha).2
      obtain ⟨V,hV⟩ := D.count
      exact ⟨V,fun _ => hV⟩
    · exact ⟨∅,fun h => False.elim (ha h)⟩
  choose V hV using hall
  refine ⟨G,Q,V,sub,?_,?_,hV⟩
  · refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) he
    intro a ha
    obtain ⟨hi,hh⟩ := mem_sdiff.mp ha
    exact mem_filter.mpr ⟨hi,fun hg => hh (mem_filter.mpr ⟨hi,hg⟩)⟩
  · intro a ha b hb hne
    exact disjoint_left.mpr fun {n} hn hn' =>
      hne (hQ (sub ha) (sub hb) (big_unique ((hV a ha).2 n hn) ((hV b hb).2 n hn')))

theorem exact_sparse {z : ℕ → ℝ} {c τ η : ℝ} (hτ : 0 < τ) (hη : 0 < η)
    (H : SparseFibre z c) (D : InnerRich z c τ η) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∃ (G : Finset ℕ) (Q : ℕ → ℕ) (V : ℕ → Finset ℕ),
      G ⊆ Icc 1 (scale τ X) ∧ (((Icc 1 (scale τ X) \ G).card : ℝ) ≤ ε * scale τ X) ∧
      (↑G : Set ℕ).PairwiseDisjoint V ∧
      ∀ a ∈ G, (X:ℝ)^(1-τ-η) ≤ (V a).card ∧ ((V a).card:ℝ) ≤ (X:ℝ)^(1-τ+η) ∧
        ∀ n ∈ V a, (X:ℝ)^(1-η) ≤ n ∧
          |(n.primeFactors.card:ℝ)-1-(scale τ X:ℝ)^τ| ≤ (1/log (scale τ X))*(scale τ X:ℝ)^τ ∧
          Capped (scale τ X) a (Q a) X (exactLow τ (scale τ X)) (exactHigh τ (scale τ X)) n := by
  filter_upwards [lower_sparse H (Omega22.scale_atTop hτ) D ε hε,
    upper_for_family τ η hτ hη, large_values hτ η hη] with X h hu hlarge
  obtain ⟨G,Q,V,hs,hh,hd,hV⟩ := h
  refine ⟨G,Q,V,hs,hh,hd,?_⟩
  intro a ha
  obtain ⟨hl,hv⟩ := hV a ha
  refine ⟨hl,hu _ ?_,fun n hn => ⟨hlarge _ _ _ _ (weaken (hv n hn)),exact_range (hv n hn),hv n hn⟩⟩
  intro n hn
  obtain ⟨hstr,hX,hk,_⟩ := weaken (hv _ hn)
  have hn1 := hstr.1.2.1.2.1
  exact ⟨by omega,hX,by omega⟩




#print axioms sparse_choice
#print axioms exact_sparse
end Korselt.Almost
