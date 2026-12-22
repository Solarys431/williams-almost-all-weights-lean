module

public import WideGRH

@[expose] public section
noncomputable section
namespace Korselt.Almost
open Finset Filter Real
set_option autoImplicit false

def RowCap (Y M : ℕ) [NeZero M] (P : Finset ℕ) : Prop :=
  ∀ {ι : Type} (C : Finset ι) (T : Finset ℕ), T ⊆ P → (P.card:ℝ)/2 ≤ T.card →
  ∀ (φ : ι → DirichletCharacter ℂ M) (ζ : ι → ℝ) (_hζ : ∀ ψ ∈ C, ζ ψ = 1 ∨ ζ ψ = -1)
    (_hinj : ∀ ψ ∈ C, ∀ ψ' ∈ C, φ ψ = φ ψ' → ζ ψ = ζ ψ' → ψ = ψ')
    (t : ι → ℕ → ℝ) (r : ℝ) (_hr : 2 * π * r ≤ 1 / 2)
    (_hval : ∀ ψ ∈ C, ∀ p ∈ T, φ ψ p * (ζ ψ : ℂ) = Complex.exp (↑(2 * π * t ψ p) * Complex.I))
    (_hd : ∀ ψ ∈ C, ∑ p ∈ T, |t ψ p - round (t ψ p)| ≤ r * T.card),
    (C.card:ℝ) * P.card ≤ 384 * Y * (log (6*Y:ℕ))^2

theorem row_cap_grh (grh : Ipotesi.GRH) {θ β C : ℝ} (ht : 0 < θ)
    (hb : 1/2+θ < β) (hb1 : β < 1) (hc : 0 < C) :
    ∀ᶠ Y : ℕ in atTop, ∀ {q a M : ℕ} [NeZero M] {P : Finset ℕ},
      Pool Y a q P → M ≤ q^2 → (Y:ℝ)^β ≤ P.card →
      log q ≤ C*(Y:ℝ)^θ*log Y → RowCap Y M P := by
  filter_upwards [wide_bound_grh grh ht hb hb1 hc,eventually_ge_atTop (2:ℕ)]
    with Y h hy q a M _ P hp hm hc' hq
  intro ι S T hs hT φ ζ hζ hi t r hr hv hd
  refine wide_prune hy S T ?_ ?_ φ ζ hζ hi t r hr hv hd P.card ((Y:ℝ)^β/16)
    hT (by positivity) (by linarith) (h q M hp.prime.one_lt hm hq)
  · intro p hmem
    exact mem_Ioc.mpr (hp.band _ (hs hmem)).2
  · intro p hmem
    obtain ⟨hp',hl,hu⟩ := hp.band p (hs hmem)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp'.pos,by omega⟩,hp'⟩

#print axioms row_cap_grh
end Korselt.Almost
