module

public import GeneratedLoss

@[expose] public section
noncomputable section
namespace Korselt.Almost
open Sottogruppi Finset Real
open scoped Classical
set_option autoImplicit false
variable {m : ℕ} [NeZero m]

theorem group_card (T : Finset ℕ) :
    Fintype.card (subgroupAt m T) ≤ 2*m := by
  apply le_trans (Fintype.card_le_of_injective (subgroupAt m T).subtype Subtype.val_injective)
  change Fintype.card (Additive (ZMod m)ˣ × ZMod 2) ≤ _
  rw [Fintype.card_prod,ZMod.card]
  have h : Fintype.card (ZMod m)ˣ ≤ m := (Fintype.card_le_of_injective
    (fun x : (ZMod m)ˣ => (x:ZMod m)) Units.val_injective).trans_eq (ZMod.card m)
  rw [Fintype.card_congr (Additive.toMul : Additive (ZMod m)ˣ ≃ (ZMod m)ˣ)]
  omega

def mkMix {a q Y X : ℕ} {τ η B p d : ℝ} (T : Finset ℕ)
    (pool : Pool Y a q T) (hq : log q ≤ B) (hm : modulus q a = (m:ℤ))
    (hu : ∀ i ∈ T, IsUnit (i:ZMod m))
    (hd : 0 ≤ d) (hp : 0 < p) (hhalf : p ≤ 1/2)
    (ht : ∀ χ, χ ∉ ann (phaseMap m) T → d * T.card < Sottogruppi.dist (phaseMap m) T χ)
    (he : T.card*p = (Y:ℝ)^τ) (hlog : log p ≤ -(1-τ-η/4)*log (2*Y))
    (hsize : log (4*(Fintype.card (subgroupAt m T):ℝ)) ≤ (η/4)*log X)
    (htail : log (4*(Fintype.card (subgroupAt m T):ℝ)) < (Y:ℝ)^τ*(1/log Y)^2/8)
    (hgap : log (4*(Fintype.card (subgroupAt m T):ℝ)) < 4 * (Y:ℝ)^τ * d^2) :
    Mixing Y a q X τ η B where
  primes := T
  pool := pool
  qlog := hq
  M := m
  mod_eq := hm
  size := T.card
  p i := (enumT T i).val
  inj := Subtype.val_injective.comp (enumT T).injective
  mem i := (enumT T i).property
  G := subgroupAt m T
  g := labelsT m T
  bit := (AddMonoidHom.snd _ _).comp (subgroupAt m T).subtype
  unit := (AddMonoidHom.fst _ _).comp (subgroupAt m T).subtype
  parity := by
    intro i
    change (labelAt m (enumT T i).val).2 = 1
    rw [labelAt,dite_eq_left (hu _ (enumT T i).property)]
  residue := by
    intro i
    change ((labelAt m (enumT T i).val).1.toMul : ZMod m) = _
    rw [labelAt,dite_eq_left (hu _ (enumT T i).property)]
    exact (hu _ (enumT T i).property).unit_spec
  prob := p
  hpos := hp
  hle := by linarith
  mean := he
  decay := hlog
  groupSize := hsize
  tails := htail
  gap := 4 * (Y:ℝ)^τ * d^2
  separation := hgap
  mixing ψ h := by
    rw [← he]
    exact loss_generators T ψ h hd hp hhalf ht

#print axioms group_card
#print axioms mkMix
end Korselt.Almost
