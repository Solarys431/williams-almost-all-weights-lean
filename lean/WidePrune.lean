module

public import WideBand

@[expose] public section
noncomputable section
namespace Korselt.Almost
open Incroci Finset Real
open scoped Classical
set_option autoImplicit false
variable {ι : Type*}

theorem wide_prune {M : ℕ} [NeZero M] {Y : ℕ} (hY : 2 ≤ Y) (C : Finset ι) (T : Finset ℕ)
    (hI : T ⊆ Ioc (2 * Y) (3 * Y)) (hTI : T ⊆ wide Y)
    (φ : ι → DirichletCharacter ℂ M) (ζ : ι → ℝ) (hζ : ∀ ψ ∈ C, ζ ψ = 1 ∨ ζ ψ = -1)
    (hinj : ∀ ψ ∈ C, ∀ ψ' ∈ C, φ ψ = φ ψ' → ζ ψ = ζ ψ' → ψ = ψ')
    (t : ι → ℕ → ℝ) (r : ℝ) (hr : 2 * π * r ≤ 1 / 2)
    (hval : ∀ ψ ∈ C, ∀ p ∈ T, φ ψ p * (ζ ψ : ℂ) = Complex.exp (↑(2 * π * t ψ p) * Complex.I))
    (hd : ∀ ψ ∈ C, ∑ p ∈ T, |t ψ p - round (t ψ p)| ≤ r * T.card)
    (N E : ℝ) (hN : N / 2 ≤ T.card) (hE0 : 0 ≤ E) (hEN : E ≤ N / 16)
    (hφ : ∀ ϕ : DirichletCharacter ℂ M, ϕ ≠ 1 →
      ‖∑ p ∈ wide Y, (logW Y p : ℂ) * ϕ p‖ ≤ E) :
    (C.card : ℝ) * N ≤ 384 * Y * (log (6*Y:ℕ))^2 := by
  let I := wide Y
  let w := logW Y
  set χ : ι → ℕ → ℂ := fun ψ p => φ ψ p with hχdef
  obtain ⟨hw0,hw1I,hWle⟩ := wide_terms hY
  have hw1 : ∀ p ∈ T, 1 ≤ w p := fun p hp => hw1I p (hI hp)
  have hreal : ∀ ψ ∈ C, (T.card : ℝ) * (1 - 2 * π * r) ≤ ∑ p ∈ T, (χ ψ p * (ζ ψ : ℂ)).re :=
    fun ψ hψ => somma_reale T (fun p => χ ψ p * (ζ ψ : ℂ)) (t ψ) r (hval ψ hψ) (hd ψ hψ)
  have hinj' : ∀ ψ ∈ C, ∀ ψ' ∈ C, χ ψ = χ ψ' → ζ ψ = ζ ψ' → ψ = ψ' :=
    fun ψ hψ ψ' hψ' h1 h2 => hinj ψ hψ ψ' hψ' (ext_naturali h1) h2
  have hχ : ∀ ψ ∈ C, ∀ p ∈ I, ‖χ ψ p‖ ≤ 1 := fun ψ _ p _ => DirichletCharacter.norm_le_one _ _
  have hE := incroci_dirichlet C I w φ E hφ
  have hmain := prima_disuguaglianza C I T w χ ζ (2 * π * r) (by linarith) hTI hw0 hw1 hreal hζ
    hinj' hχ E hE0 hE
  have hW0 : 0 ≤ ∑ p ∈ I, w p := sum_nonneg hw0
  have hlim := limite_righe (Nat.cast_nonneg C.card) hW0 hmain
  -- (1 − 2πr)² ≥ 1/4
  have hq : (1 : ℝ) / 4 ≤ (1 - 2 * π * r) ^ 2 := by nlinarith
  have hT0 : (0 : ℝ) ≤ T.card := Nat.cast_nonneg _
  have hN0 : 0 ≤ N := by linarith
  have hbase : N / 16 ≤ (T.card : ℝ) * (1 - 2 * π * r) ^ 2 - E := by nlinarith
  have hj0 : (0 : ℝ) ≤ C.card := Nat.cast_nonneg _
  have h1 : (C.card : ℝ) * (N / 16) ≤ (C.card : ℝ) * ((T.card : ℝ) * (1 - 2 * π * r) ^ 2 - E) :=
    mul_le_mul_of_nonneg_left hbase hj0
  change _ ≤ 12*(Y:ℝ)*(log (6*Y:ℕ))^2 at hWle
  dsimp [w,I] at hlim h1
  linarith only [hWle,h1,hlim]

#print axioms wide_prune
end Korselt.Almost
