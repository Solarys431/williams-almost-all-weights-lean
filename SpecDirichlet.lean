import Mathlib
set_option autoImplicit false
noncomputable section
namespace Korselt.Ipotesi

def GRH : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2

end Korselt.Ipotesi
end
