module

public import AmbientRows

@[expose] public section
open Finset Real
noncomputable section
namespace Korselt.Almost
open Sottogruppi
open scoped Classical
set_option autoImplicit false

def phaseMap (m : ℕ) [NeZero m] (p : ℕ) :=
  turnHom (labelAt m p)

theorem choose_pruned {Y m : ℕ} [NeZero m] {P : Finset ℕ}
    (hu : ∀ p ∈ P, IsUnit (p:ZMod m)) (hc : RowCap Y m P)
    {r : ℝ} (hr : 0 ≤ r) (hr1 : 2*π*r ≤ 1/2)
    {K : ℕ} (hk : 384 * (Y:ℝ) * (log (6*Y:ℕ))^2 ≤ (K:ℝ) * P.card)
    (hp : 0 < P.card) (hcost : 6*r*((Nat.log 2 K:ℝ)+1) ≤ 1/2) :
    ∃ T ⊆ P, (P.card:ℝ) ≤ 2*T.card ∧
      ∀ ψ, ψ ∉ ann (phaseMap m) T → r/K*T.card < Sottogruppi.dist (phaseMap m) T ψ := by
  let e := phaseMap m
  have bound (T : Finset ℕ) (ht : T ⊆ P) (hs : (P.card:ℝ) ≤ 2*T.card) :
      (quasi e r T).card ≤ K := by
    choose t hv hd using fun (ψ : AddChar (Ambient m) ℂ) (p : ℕ) =>
      real_phase (labelAt m p) ψ
    have H := hc (quasi e r T) T ht (by linarith) outer sgn
      (fun ψ _ => (sign_value ψ).1) (fun ψ _ ψ' _ => outer_inj ψ ψ') t r hr1
      (fun ψ _ p h => (label_eval ψ (hu p (ht h))).trans (hv ψ p))
      (by
        intro ψ hψ
        simp_rw [hd]
        exact (mem_filter.mp hψ).2)
    exact_mod_cast le_of_mul_le_mul_right (H.trans hk)
      (by exact_mod_cast hp : (0:ℝ) < P.card)
  obtain ⟨T,ht,hs,_,_,_,hd⟩ := potatura e P r hr K bound hcost
  exact ⟨T,ht,hs,hd⟩

#print axioms choose_pruned
end Korselt.Almost
