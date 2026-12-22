module

public import WindowSum

@[expose] public section
noncomputable section
namespace Korselt.Almost
open Finset
open scoped Classical
set_option autoImplicit false
namespace Window


theorem size_initial (n : ℕ) : (window 0 n).card ≤ n^4 := by
  let f (p : Quad ℤ) := (points p (false,false,false),points p (true,false,false),
    points p (false,true,false),points p (false,false,true))
  let I := Ioc (0:ℤ) (n:ℤ)
  have he : (I ×ˢ I ×ˢ I ×ˢ I).card = n^4 := by
    simp only [card_product,I,Int.card_Ioc,sub_zero, Int.toNat_natCast]
    ring
  rw [← he]
  apply card_le_card_of_injOn f
  · intro p hp
    have H := in_window.mp hp
    change f p ∈ (I ×ˢ I ×ˢ I ×ˢ I : Finset (Quad ℤ))
    simp only [mem_product,f,I,mem_Ioc]
    exact ⟨H (false,false,false),H (true,false,false),H (false,true,false),H (false,false,true)⟩
  · rintro ⟨t,u,v,x⟩ _ ⟨a,b,c,y⟩ _ heq
    simp only [f,points,corners,Prod.mk.injEq] at heq
    simp only [Prod.mk.injEq]
    omega

theorem prefix_bound {q n : ℕ} [NeZero q] (hq : 2*n < q) (f : ℕ → ℝ)
    {t : ℝ} (h : raw 0 n f ≤ t^8 * (window 0 n).card) :
    cubeMean (clip 0 n q f) ≤ t^8 := by
  have hp : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  rw [cube_clip hq,div_le_iff₀ (by positivity)]
  exact h.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast
    ((size_initial n).trans (Nat.pow_le_pow_left (show n ≤ q by omega) 4))) (by positivity))

#print axioms prefix_bound
end Window
end Korselt.Almost
