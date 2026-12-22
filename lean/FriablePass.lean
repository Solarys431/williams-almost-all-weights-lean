module

public import CenteredExpansion
public import OddCube

@[expose] public section
noncomputable section
namespace Korselt.Almost
open Finset
open scoped Classical
set_option autoImplicit false
namespace Window

open Filter Real

/-- The nonempty subsystems of the eight integer forms. The box is fixed
even when a form is dropped. This is a premise, not Lachand's theorem. -/
def FriableForms (z : ℕ → ℝ) (r : ℝ) : Prop :=
  ∀ s : Finset V, s.Nonempty → ∀ e : ℝ, 0 < e → ∀ᶠ Y : ℕ in atTop,
    |mixed Y (4*Y) (smoothFlag (z Y)) s - (window Y (4*Y)).card * r^s.card| ≤ e*(Y:ℝ)^4

theorem raw_center {z : ℕ → ℝ} {r : ℝ} (hr : |r| ≤ 1) (H : FriableForms z r)
    (t : ℝ) (ht : 0 < t) :
    ∀ᶠ Y : ℕ in atTop, |raw Y (4*Y) (fun x => smoothFlag (z Y) x - r)| ≤ t^8*(Y:ℝ)^4 := by
  let e := t^8/256
  have he : 0 < e := by unfold e; positivity
  have HH : ∀ᶠ Y : ℕ in atTop, ∀ s ∈ (univ : Finset V).powerset,
      |mixed Y (4*Y) (smoothFlag (z Y)) s - (window Y (4*Y)).card * r^s.card| ≤ e*(Y:ℝ)^4 :=
    (eventually_all_finset (univ : Finset V).powerset).mpr (by
      intro s _
      rcases eq_empty_or_nonempty s with h|h
      · subst s
        exact Eventually.of_forall fun Y => by
          simp only [mix_empty,card_empty,pow_zero,mul_one,sub_self,abs_zero]
          positivity
      exact H s h e he)
  filter_upwards [HH] with Y hy
  exact (center_bound (smoothFlag (z Y)) hr
      (show 0 ≤ e*(Y:ℝ)^4 by positivity)
      (K:=((window Y (4*Y)).card:ℝ)) (l:=Y) (n:=4*Y)
      (fun s => hy s (mem_powerset.mpr (subset_univ _)))).trans_eq (by unfold e; ring)

theorem friable_pass {z : ℕ → ℝ} {r : ℝ} (hr : |r| ≤ 1) (H : FriableForms z r) :
    SmoothOdd z r := by
  intro t ht
  filter_upwards [raw_center hr H t ht, eventually_ge_atTop 1] with Y hY hy
  let q := 12*Y+1
  have hq : 2*(4*Y) < q := by unfold q; omega
  have hne : NeZero q := ⟨by omega⟩
  have hp : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  refine ⟨q,by unfold q; omega,by unfold q; omega,⟨6*Y,by unfold q; omega⟩,hne,?_⟩
  have he : centered Y q (z Y) r = clip Y (4*Y) q (fun x => smoothFlag (z Y) x - r) := by
    funext x; simp [centered,clip]
  rw [he,cube_clip hq,div_le_iff₀ (by positivity)]
  exact (le_abs_self _).trans (hY.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ Y)
      (by exact_mod_cast (show Y ≤ q by omega)) 4) (by positivity)))

#print axioms friable_pass
end Window
end Korselt.Almost
