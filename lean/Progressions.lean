module

public import SupplyClass

@[expose] public section
noncomputable section
namespace Korselt.Almost
open Finset Filter Real
open scoped Classical
set_option autoImplicit false

/-- Uniform supply of primes in reduced residue classes. -/
def Progressions (θ C : ℝ) : Prop :=
  ∀ᶠ Y : ℕ in atTop, ∀ L g : ℕ, 0 < L →
    L ≤ (12*Y^2)^⌊level θ Y⌋₊ → g.Coprime L →
    ∃ T : Finset ℕ, Y ≤ T.card ∧ ∀ q ∈ T,
      q.Prime ∧ 3*Y < q ∧ q ≡ g [MOD L] ∧ log q ≤ C*(Y:ℝ)^θ*log Y

/-- Remaining character and size estimates on a compatible family. -/
def Pruning (c τ η θ C : ℝ) (k : ℕ) : Prop :=
  ∀ᶠ X : ℕ in atTop, let Y := scale τ X; ∀ a q w : ℕ, ∀ T : Finset ℕ, Pool Y a q T →
    log q ≤ C*(Y:ℝ)^θ*log Y →
    (2^w)^k ≤ ((2^k)^(2^k))^2 * (8*(2*Y)^2) →
    c*Y/2 ≤ ((Nat.log 2 (4*Y)+1:ℕ):ℝ)^2 * ((2:ℝ)^w * T.card) * log (3*Y:ℕ) →
    Nonempty (Mixing Y a q X τ η (C*(Y:ℝ)^θ*log Y))

theorem options_of_estimates {c τ η θ C : ℝ} {k : ℕ}
    (ht : 0 < τ) (hc : 0 < c)
    (pr : Progressions θ C) (cut : Pruning c τ η θ C k) :
    Options (level θ) c τ η θ C := by
  filter_upwards [(Omega22.scale_atTop ht).eventually pr,cut,
    (Omega22.scale_atTop ht).eventually_ge_atTop 1] with X hpr hcut h1
  let Y := scale τ X
  intro a ha he
  change 1 ≤ Y at h1
  obtain ⟨T,_,w,L,g,hk,hw,hl,hb,hg,_,hr⟩ := compatible ha hc he k
  obtain ⟨S,hs,hq⟩ := hpr L g hl hb hg
  refine ⟨S,hs,?_⟩
  intro q hmem
  obtain ⟨hp,hy,hg',hlog⟩ := hq q hmem
  apply hcut a q w T (hr q hp hy hg') hlog hk
  apply le_trans he
  apply mul_le_mul_of_nonneg_right _ (log_nonneg (by exact_mod_cast (show 1 ≤ 3*Y by omega)))
  exact_mod_cast hw

#print axioms options_of_estimates
end Korselt.Almost
