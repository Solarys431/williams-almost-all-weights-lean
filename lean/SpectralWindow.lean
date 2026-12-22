module

public import LowerHeight

@[expose] public section

/- The hypotheses are local geometric and spectral inequalities.
No success probability or cardinality of a successful family is an input. -/
set_option autoImplicit false
noncomputable section
namespace Korselt.Almost
open Finset Filter Real Korselt.Selection
open scoped Classical

structure Spectral (Y a q X l u : ℕ) (target : ℝ) where
  primes : Finset ℕ
  pool : Pool Y a q primes
  height : q * (3*Y)^u ≤ X
  lower : 0 < l
  M : ℕ
  mod_eq : modulus q a = (M : ℤ)
  size : ℕ
  p : Fin size → ℕ
  inj : Function.Injective p
  mem : ∀ i, p i ∈ primes
  G : Type
  [group : AddCommGroup G]
  [fin : Fintype G]
  g : Fin size → G
  bit : G →+ ZMod 2
  unit : G →+ Additive (ZMod M)ˣ
  parity : ∀ i, bit (g i) = 1
  residue : ∀ i, ((Additive.toMul (unit (g i)) : (ZMod M)ˣ) : ZMod M) = p i
  prob : ℝ
  x : ℝ
  y : ℝ
  gap : ℝ
  hprob : prob ∈ Set.Icc (0:ℝ) 1
  hx : 0 < x
  hx1 : x ≤ 1
  hy : 1 ≤ y
  damp : ∀ ψ : AddChar G ℂ, ψ ≠ 0 → gap ≤ loss (fun _ => prob) g ψ
  budget : (Fintype.card G : ℝ) * Real.exp (-gap) + (Fintype.card G : ℝ) *
    (gen (fun _ : Fin size => prob) univ x / x ^ (l - 1) +
     gen (fun _ : Fin size => prob) univ y / y ^ (u + 1) + (⌊target⌋₊:ℝ) * prob ^ l) < 1


theorem Spectral.count {Y a q X l u : ℕ} {target : ℝ} (D : Spectral Y a q X l u target) :
    ∃ V : Finset ℕ, target ≤ V.card ∧ ∀ n ∈ V, Capped Y a q X l u n := by
  let := D.group
  let := D.fin
  obtain ⟨V,h,hV⟩ := pooled_count (m:=⌊target⌋₊) D.pool D.p D.inj D.mem D.g D.bit D.unit
    D.parity D.residue D.mod_eq D.lower D.height D.hprob D.hx D.hx1 D.hy D.damp D.budget
  refine ⟨V,le_trans (Nat.lt_floor_add_one target).le ?_,hV⟩
  exact_mod_cast h

def SpectralSupply (z : ℕ → ℝ) (c τ η : ℝ) : Prop :=
  ∀ᶠ X : ℕ in atTop, ∃ Q : ℕ → ℕ, Set.InjOn Q (↑(Icc 1 (scale τ X)) : Set ℕ) ∧
    ∀ a ∈ Icc 1 (scale τ X), Eligible (scale τ X) a (z (scale τ X)) (c * scale τ X) →
      Nonempty (Spectral (scale τ X) a (Q a) X (low τ (scale τ X)) (high τ (scale τ X))
        ((X:ℝ)^(1-τ-η)))

theorem lower_from_spectrum {z : ℕ → ℝ} {c τ η : ℝ} (H : Model z c)
    (ht : Tendsto (scale τ) atTop atTop) (choices : SpectralSupply z c τ η)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∃ (G : Finset ℕ) (Q : ℕ → ℕ) (V : ℕ → Finset ℕ),
      G ⊆ Icc 1 (scale τ X) ∧ (((Icc 1 (scale τ X) \ G).card : ℝ) ≤ ε * scale τ X) ∧
      (↑G : Set ℕ).PairwiseDisjoint V ∧
      ∀ a ∈ G, (X:ℝ)^(1-τ-η) ≤ (V a).card ∧
        ∀ n ∈ V a, Capped (scale τ X) a (Q a) X (low τ (scale τ X)) (high τ (scale τ X)) n := by
  filter_upwards [ht.eventually (many_fibres H ε hε), choices] with X he hX
  let Y := scale τ X
  obtain ⟨Q,hQ,hD⟩ := hX
  let G := (Icc 1 Y).filter (fun a => Eligible Y a (z Y) (c*Y))
  have sub : G ⊆ Icc 1 Y := filter_subset _ _
  have hall (a : ℕ) : ∃ V : Finset ℕ, a ∈ G → (X:ℝ)^(1-τ-η) ≤ V.card ∧
      ∀ n ∈ V, Capped Y a (Q a) X (low τ Y) (high τ Y) n := by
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

theorem spectral_sandwich {z : ℕ → ℝ} {c τ η : ℝ} (hτ : 0 < τ) (hη : 0 < η)
    (H : Model z c) (D : SpectralSupply z c τ η) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∃ (G : Finset ℕ) (Q : ℕ → ℕ) (V : ℕ → Finset ℕ),
      G ⊆ Icc 1 (scale τ X) ∧ (((Icc 1 (scale τ X) \ G).card : ℝ) ≤ ε * scale τ X) ∧
      (↑G : Set ℕ).PairwiseDisjoint V ∧
      ∀ a ∈ G, (X:ℝ)^(1-τ-η) ≤ (V a).card ∧ ((V a).card:ℝ) ≤ (X:ℝ)^(1-τ+η) ∧
        ∀ n ∈ V a, (X:ℝ)^(1-η) ≤ n ∧ Capped (scale τ X) a (Q a) X (low τ (scale τ X)) (high τ (scale τ X)) n := by
  filter_upwards [lower_from_spectrum H (Omega22.scale_atTop hτ) D ε hε,
    upper_for_family τ η hτ hη, large_values hτ η hη] with X h hu hlarge
  obtain ⟨G,Q,V,hs,hh,hd,hV⟩ := h
  refine ⟨G,Q,V,hs,hh,hd,?_⟩
  intro a ha
  obtain ⟨hl,hv⟩ := hV a ha
  refine ⟨hl,hu _ ?_,fun n hn => ⟨hlarge _ _ _ _ (hv n hn),hv n hn⟩⟩
  intro n hn
  obtain ⟨hstr,hX,hk,_⟩ := hv _ hn
  have hn1 := hstr.1.2.1.2.1
  exact ⟨by omega,hX,by omega⟩

#print axioms Spectral.count
#print axioms spectral_sandwich
#check @spectral_sandwich
end Korselt.Almost
