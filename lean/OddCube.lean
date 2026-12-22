module

public import OneSupply

@[expose] public section
noncomputable section
namespace Korselt.Almost
open Finset
open scoped Classical
set_option autoImplicit false

open Filter Real

theorem third_eq_cube {q : ℕ} [NeZero q] (ho : Odd q) (f : ZMod q → ℝ) :
    thirdMean f = cubeMean f := by
  have inv : ∃ t : ZMod q, t * 2 = 1 := by
    obtain ⟨k,hk⟩ := ho
    refine ⟨(k:ZMod q)+1,?_⟩
    have H : ((2:ZMod q) * k + 1) = 0 := by
      have hh := congrArg (fun n : ℕ => (n:ZMod q)) hk
      push_cast at hh
      simpa using hh.symm
    linear_combination H
  obtain ⟨t,ht⟩ := inv
  let e : ZMod q ≃ ZMod q := {
    toFun := fun v => v + v
    invFun := fun v => t*v
    left_inv := fun v => by dsimp only; rw [← two_mul,← mul_assoc,ht,one_mul]
    right_inv := fun v => by dsimp only; rw [← two_mul,← mul_assoc,mul_comm 2,ht,one_mul] }
  have eq (g : ZMod q → ℝ) : av (fun v => g (v+v)) = av g := by
    unfold av
    rw [Fintype.sum_equiv e (fun v => g (v+v)) g (fun _ => rfl)]
  unfold thirdMean cubeMean
  exact congrArg av (funext fun i => congrArg av (funext fun j =>
    eq (fun v => av fun x => delta (delta (delta f i) j) v x)))

def SmoothOdd (z : ℕ → ℝ) (ρ : ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → ∀ᶠ Y : ℕ in atTop,
    ∃ q : ℕ, 12*Y < q ∧ q ≤ 24*Y ∧ Odd q ∧
      ∃ _ : NeZero q, cubeMean (centered Y q (z Y) ρ) ≤ t^8

theorem SmoothOdd.cube {z : ℕ → ℝ} {ρ : ℝ} (h : SmoothOdd z ρ) : SmoothCube z ρ := by
  intro t ht
  filter_upwards [h t ht] with Y H
  obtain ⟨q,hq,hq',ho,hn,hc⟩ := H
  exact ⟨q,by omega,hq',hn,by rwa [third_eq_cube ho]⟩
#print axioms third_eq_cube
end Korselt.Almost
