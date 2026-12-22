module

public import AtomCost
public import BudgetLog

@[expose] public section

namespace Korselt.Almost
open Finset Filter Real Korselt.Selection
noncomputable section
set_option autoImplicit false

theorem exp_cost {D x : ℝ} (hd : 0 < D) (hx : log (4*D) < x) :
    D * exp (-x) < 1 / 4 := by
  rw [exp_neg,← div_eq_mul_inv,div_lt_div_iff₀ (exp_pos _) (by norm_num : (0:ℝ)<4)]
  have he := (log_lt_iff_lt_exp (by positivity : 0 < 4*D)).mp hx
  linarith

structure Mixing (Y a q X : ℕ) (τ η B : ℝ) where
  primes : Finset ℕ
  pool : Pool Y a q primes
  qlog : Real.log q ≤ B
  M : ℕ
  mod_eq : modulus q a = (M : ℤ)
  size : ℕ
  p : Fin size → ℕ
  inj : Function.Injective p
  mem : ∀ i, p i ∈ primes
  G : Type
  [group : AddCommGroup G]
  [fin : Fintype G]
  g : Fin size → G
  bit : G →+ ZMod 2
  unit : G →+ Additive (ZMod M)ˣ
  parity : ∀ i, bit (g i) = 1
  residue : ∀ i, ((Additive.toMul (unit (g i)) : (ZMod M)ˣ) : ZMod M) = p i
  prob : ℝ
  hpos : 0 < prob
  hle : prob ≤ 1
  mean : size * prob = (Y:ℝ)^τ
  decay : log prob ≤ -(1-τ-η/4)*log (2 * Y)
  groupSize : log (4*(Fintype.card G:ℝ)) ≤ (η/4)*log X
  tails : log (4*(Fintype.card G:ℝ)) < (Y:ℝ)^τ*(1/log Y)^2/8
  gap : ℝ
  separation : log (4*(Fintype.card G:ℝ)) < gap
  mixing : ∀ ψ : AddChar G ℂ, ψ ≠ 0 →
    gap ≤ loss (fun _ => prob) g ψ

def Mixing.complete {Y a q X : ℕ} {τ η B : ℝ} (h : Mixing Y a q X τ η B)
    (hy : 1 < log Y)
    (ha : (@Fintype.card h.G h.fin:ℝ) * ((⌊(X:ℝ)^(1-τ-η)⌋₊:ℝ) *
      h.prob ^ exactLow τ Y) < 1 / 4) :
    Pruned Y a q (exactLow τ Y) (exactHigh τ Y) ((X:ℝ)^(1-τ-η)) B where
  primes := h.primes
  pool := h.pool
  qlog := h.qlog
  lower := by
    have hl := log_pos_iff (show 0 ≤ (Y:ℝ) by positivity) |>.mp (show 0 < log Y by linarith)
    have hp : 0 < (Y:ℝ) := by linarith
    have e : 0 < 1-1/log Y := sub_pos.mpr ((div_lt_one (by linarith : 0 < log Y)).mpr hy)
    exact Nat.ceil_pos.mpr (mul_pos e (rpow_pos_of_pos hp _))
  M := h.M
  mod_eq := h.mod_eq
  size := h.size
  p := h.p
  inj := h.inj
  mem := h.mem
  G := h.G
  group := h.group
  fin := h.fin
  g := h.g
  bit := h.bit
  unit := h.unit
  parity := h.parity
  residue := h.residue
  prob := h.prob
  x := 1-(1/log Y)/2
  y := 1+(1/log Y)/2
  gap := h.gap
  hprob := ⟨h.hpos.le,h.hle⟩
  hx := by linarith [(div_lt_one (by linarith : 0 < log Y)).mpr hy]
  hx1 := by have : 0 < log Y := by linarith
            exact sub_le_self _ (by positivity)
  hy := by have : 0 < log Y := by linarith
           exact le_add_of_nonneg_right (by positivity)
  damp := h.mixing
  budget := by
    let := h.group
    let := h.fin
    have e : (0:ℝ) < @Fintype.card h.G h.fin := by exact_mod_cast Fintype.card_pos
    exact budget_of_log hy ⟨h.hpos.le,h.hle⟩ h.mean e.le (exp_cost e h.separation)
      (exp_cost e h.tails) ha

#print axioms Mixing.complete
end
end Korselt.Almost
