import Mathlib
set_option autoImplicit false
noncomputable section
namespace Korselt.Almost
open Finset
open scoped Classical
def supply (Y a : ℕ) (z : ℝ) :=
  ((Ioc (2*Y) (3*Y)).filter Nat.Prime).filter fun p =>
    ∀ q ∈ ((p-a)*(p+a)).primeFactors, (q:ℝ) ≤ z

def Eligible (Y a : ℕ) (z m : ℝ) : Prop :=
  m/2 ≤ ((supply Y a z).card:ℝ)*Real.log (3*Y:ℕ)
end Korselt.Almost
end
