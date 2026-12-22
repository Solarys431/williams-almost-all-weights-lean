module

public import ModelBridge
public import DensitaWilliams

@[expose] public section

noncomputable section
namespace Korselt.Almost
open Finset Filter Real
open scoped Classical
set_option autoImplicit false

def SmoothMoments (z : ℕ → ℝ) (c : ℝ) (w : ℕ → ℕ → ℝ) : Prop :=
  ∀ W : ℕ, ∀ δ : ℝ, 0 < δ → ∀ᶠ Y : ℕ in atTop,
    c*(Y:ℝ)^2 - δ*(Y:ℝ)^2 ≤ firstMass Y (periodicCount z w W Y) ∧
    secondMass Y (periodicCount z w W Y) ≤ c^2*(Y:ℝ)^3 + δ*(Y:ℝ)^3

def toModel {z : ℕ → ℝ} {w : ℕ → ℕ → ℝ} {c : ℝ}
    (hc : 0 < c) (hu : UniformCube w) (hm : SmoothMoments z c w) : Model z c where
  B := periodicCount z w
  pos := hc
  compare := comparison z hu
  moments := by
    intro W δ hd
    filter_upwards [hm W δ hd] with Y h
    rw [Nat.card_Icc,Nat.add_sub_cancel]
    convert h using 2 <;> ring

def exactLow (τ : ℝ) (Y : ℕ) := ⌈(1-1/log Y) * (Y:ℝ)^τ⌉₊
def exactHigh (τ : ℝ) (Y : ℕ) := ⌊(1+1/log Y) * (Y:ℝ)^τ⌋₊

theorem exact_range {τ : ℝ} {Y a q X n : ℕ}
    (h : Capped Y a q X (exactLow τ Y) (exactHigh τ Y) n) :
    |(n.primeFactors.card:ℝ)-1-(Y:ℝ)^τ| ≤ (1/log Y)*(Y:ℝ)^τ := by
  have hu := Nat.floor_le (show 0 ≤ (1+1/log Y) * (Y:ℝ)^τ by
    rcases Nat.eq_zero_or_pos Y with rfl|hp
    · simp only [Nat.cast_zero, log_zero, div_zero, add_zero, one_mul]
      exact Real.rpow_nonneg le_rfl _
    · have := log_nonneg (show (1:ℝ) ≤ Y by exact_mod_cast hp)
      positivity)
  have hlo : (1-1/log Y)*(Y:ℝ)^τ + 1 ≤ n.primeFactors.card := by
    exact (add_le_add_left (Nat.le_ceil _) 1).trans (by exact_mod_cast h.2.2.1)
  have hhi : (n.primeFactors.card:ℝ) ≤ (1+1/log Y)*(Y:ℝ)^τ + 1 :=
    le_trans (by exact_mod_cast h.2.2.2.1 : (n.primeFactors.card:ℝ) ≤ (exactHigh τ Y:ℝ)+1)
      (add_le_add_left hu 1)
  rw [abs_le]
  constructor <;> linarith

theorem weaken {τ : ℝ} {Y a q X n : ℕ}
    (h : Capped Y a q X (exactLow τ Y) (exactHigh τ Y) n) :
    Capped Y a q X (low τ Y) (high τ Y) n := by
  obtain ⟨hs,hx,hl,hu,rest⟩ := h
  exact ⟨hs,hx,(Nat.succ_le_succ (Nat.floor_le_ceil _)).trans hl,
    hu.trans (Nat.succ_le_succ (Nat.floor_le_ceil _)),rest⟩

#print axioms weaken
#print axioms toModel
#print axioms exact_range
end Korselt.Almost
