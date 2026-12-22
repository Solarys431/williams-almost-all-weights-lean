module

public import SparseSize

@[expose] public section
namespace Korselt.Almost
open Finset Filter Real
noncomputable section
set_option autoImplicit false

def SparsePrune (α τ η θ C : ℝ) (k : ℕ) : Prop :=
  ∀ᶠ X : ℕ in atTop, let Y := scale τ X; ∀ a q w : ℕ, ∀ T : Finset ℕ, Pool Y a q T →
    log q ≤ C*(Y:ℝ)^θ*log Y →
    (2^w)^k ≤ ((2^k)^(2^k))^2 * (8*(2*Y)^2) →
    (Y:ℝ)^α ≤ ((Nat.log 2 (4*Y)+1:ℕ):ℝ)^2 * ((2:ℝ)^w * T.card) * log (3*Y:ℕ) →
    Nonempty (Mixing Y a q X τ η (C*(Y:ℝ)^θ*log Y))

theorem sparse_prune {τ η θ C β α d : ℝ} {k : ℕ}
    (ht : 0 < τ) (hd : 0 < d) (hk : 3 ≤ d*k)
    (hθ : θ ≤ β) (hβ : β+2*d < α)
    (mix : UnitMix τ η θ C β) : SparsePrune α τ η θ C k := by
  have ty := Omega22.scale_atTop ht
  filter_upwards [mix,ty.eventually_ge_atTop 1,
    ty.eventually (sparse_size (A:=2) hd hk hβ),
    ty.eventually (sparse_size (A:=4*C) hd hk (show θ+2*d < α by linarith))]
    with X H hY hB hQ
  intro Y a q w T h hq hw hsize
  have hcard := Scarto.meta_crt h hY hq (hQ w T.card hw hsize)
  apply H a q (Scarto.unita q a T) (Scarto.pool_unita h)
    (fun p hp => Scarto.unita_zmod hp) _ hq
  have hval : 2 * (Y:ℝ)^β ≤ T.card := hB w T.card hw hsize
  linarith only [hcard,hval]

#print axioms sparse_prune
end
end Korselt.Almost
