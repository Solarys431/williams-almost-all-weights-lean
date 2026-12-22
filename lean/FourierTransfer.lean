module

public import Damping
public import CountProducts

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Korselt.Almost
open Finset Korselt.Selection

variable {ι G : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup G]
  [DecidableEq G] [Fintype G]
variable {Y a q X l u m : ℕ} {P : Finset ℕ}

/- An identity in the sampled subgroup enforces parity and residue.
We use two homomorphisms, with no surjectivity assumption. -/
omit [Fintype ι] [DecidableEq ι] [DecidableEq G] [Fintype G] in
theorem hit_of_zero {M : ℕ} (p : ι → ℕ) (hin : Function.Injective p)
    (g : ι → G) (bit : G →+ ZMod 2) (unit : G →+ Additive (ZMod M)ˣ)
    (hb : ∀ i, bit (g i) = 1) (hu : ∀ i, ((Additive.toMul (unit (g i)) : (ZMod M)ˣ) : ZMod M) = p i)
    (hm : modulus q a = (M : ℤ)) (s : Finset ι) (hn : 0 < s.card)
    (zero : ∑ i ∈ s, g i = 0) : Hit a q (s.image p) := by
  have hb' := congrArg bit zero
  rw [map_sum,map_zero] at hb'
  simp_rw [hb] at hb'
  rw [sum_const,nsmul_eq_mul,mul_one,ZMod.natCast_eq_zero_iff] at hb'
  have hu' := congrArg unit zero
  rw [map_sum,map_zero] at hu'
  have he : ∏ i ∈ s, Additive.toMul (unit (g i)) = 1 :=
    congrArg Additive.toMul hu'
  have hc := congrArg (fun z : (ZMod M)ˣ => (z : ZMod M)) he
  change ((∏ i ∈ s, Additive.toMul (unit (g i)) : (ZMod M)ˣ) : ZMod M) = 1 at hc
  rw [Units.coe_prod] at hc
  simp_rw [hu] at hc
  refine ⟨(card_pos.mp hn).image p,?_,?_⟩
  · rw [card_image_of_injective _ hin]
    exact even_iff_two_dvd.mpr hb'
  · rw [hm, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub,Int.cast_natCast,
      Int.cast_one,sub_eq_zero,prod_image hin.injOn,Nat.cast_prod]
    exact hc

theorem pooled_count {M : ℕ} (pool : Pool Y a q P)
    (p : ι → ℕ) (hin : Function.Injective p) (hP : ∀ i, p i ∈ P)
    (g : ι → G) (bit : G →+ ZMod 2) (unit : G →+ Additive (ZMod M)ˣ)
    (hb : ∀ i, bit (g i) = 1) (hu : ∀ i, ((Additive.toMul (unit (g i)) : (ZMod M)ˣ) : ZMod M) = p i)
    (hm : modulus q a = (M : ℤ)) (hl : 0 < l) (hx : q * (3*Y)^u ≤ X)
    {ρ x y gap : ℝ} (hρ : ρ ∈ Set.Icc (0:ℝ) 1) (hx0 : 0 < x)
    (hx1 : x ≤ 1) (hy : 1 ≤ y)
    (hd : ∀ ψ : AddChar G ℂ, ψ ≠ 0 → gap ≤ loss (fun _ => ρ) g ψ)
    (budget : (Fintype.card G : ℝ) * Real.exp (-gap) + (Fintype.card G : ℝ) *
       (gen (fun _ : ι => ρ) univ x / x ^ (l - 1) +
        gen (fun _ : ι => ρ) univ y / y ^ (u + 1) + (m : ℝ) * ρ ^ l) < 1) :
    ∃ V : Finset ℕ, m < V.card ∧ ∀ n ∈ V, Capped Y a q X l u n := by
  let A := choices (fun _ => ρ) g 0 univ l u
  have ha : m < A.card := by
    apply more_than (fun _ => hρ) g 0 univ l u m hρ (fun _ _ => le_rfl)
      hx0 hx1 hy ∅ gap (fun ψ h _ => hd ψ h)
    simpa only [sum_empty,zero_add] using budget
  obtain ⟨V,hcard,hV⟩ := pool.family (A.image (fun s => s.image p)) (l:=l) (u:=u)
    (X:=X) (by
      intro t ht
      obtain ⟨s,hs,rfl⟩ := mem_image.mp ht
      obtain ⟨hit,_,hlo,hhi⟩ := mem_filter.mp hs
      rw [inter_univ] at hlo hhi
      have hh := hit_of_zero p hin g bit unit hb hu hm s (hl.trans_le hlo) (mem_filter.mp hit).2
      refine ⟨?_,hh,?_⟩
      · intro t h
        obtain ⟨i,_,rfl⟩ := mem_image.mp h
        exact hP i
      · rw [card_image_of_injective _ hin]
        exact ⟨hlo,hhi⟩) hx
  rw [card_image_of_injective _ (Finset.image_injective hin)] at hcard
  exact ⟨V,ha.trans_eq hcard.symm,hV⟩

#print axioms hit_of_zero
#print axioms pooled_count
#check @pooled_count
end Korselt.Almost
