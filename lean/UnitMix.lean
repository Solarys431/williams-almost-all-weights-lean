module

public import ReservoirSize

@[expose] public section
namespace Korselt.Almost
open Finset Filter Real
noncomputable section
set_option autoImplicit false

/-- Only families already consisting of units, with polynomial size. -/
def UnitMix (τ η θ C β : ℝ) : Prop :=
  ∀ᶠ X : ℕ in atTop, let Y := scale τ X; ∀ a q : ℕ, ∀ T : Finset ℕ,
    Pool Y a q T → (∀ p ∈ T, IsUnit (p : ZMod (q^2-a^2))) →
    (Y:ℝ)^β ≤ T.card → log q ≤ C*(Y:ℝ)^θ*log Y →
    Nonempty (Mixing Y a q X τ η (C*(Y:ℝ)^θ*log Y))

theorem prune_units {τ η θ C β c d : ℝ} {k : ℕ}
    (ht : 0 < τ) (hc : 0 < c) (hd : 0 < d) (hk : 3 ≤ d*k)
    (hθ : θ ≤ β) (hβ : β+2*d < 1)
    (mix : UnitMix τ η θ C β) : Pruning c τ η θ C k := by
  have ty := Omega22.scale_atTop ht
  filter_upwards [mix,ty.eventually_ge_atTop 1,
    ty.eventually (reservoir_size (A:=2) hc hd hk hβ),
    ty.eventually (reservoir_size (A:=4*C) hc hd hk (show θ+2*d < 1 by linarith))]
    with X H hY hB hQ
  intro Y a q w T h hq hw hsize
  have hcard := Scarto.meta_crt h hY hq (hQ w T.card hw hsize)
  apply H a q (Scarto.unita q a T) (Scarto.pool_unita h)
    (fun p hp => Scarto.unita_zmod hp) _ hq
  have hval : 2 * (Y:ℝ)^β ≤ T.card := hB w T.card hw hsize
  linarith only [hcard,hval]

#print axioms prune_units
end
end Korselt.Almost
