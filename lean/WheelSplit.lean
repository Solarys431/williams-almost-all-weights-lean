module

public import JoinedWilliams

@[expose] public section
noncomputable section
namespace Korselt.Almost
open Finset Filter Real
open scoped Classical
set_option autoImplicit false

def wheel (w : ℕ) := ∏ p ∈ (range w).filter Nat.Prime, p
def units (w : ℕ) := (range (wheel w)).filter (fun b => Nat.Coprime b (wheel w))
def localCount (z : ℕ → ℝ) (w r Y a : ℕ) : ℝ :=
  ∑ m ∈ Ioc (2*Y) (3*Y) with m % wheel w = r, both a (z Y) m
def normalizer (w : ℕ) := (wheel w:ℝ) / Nat.totient (wheel w)

theorem wheel_pos (w : ℕ) : 0 < wheel w :=
  prod_pos fun _ h => (mem_filter.mp h).2.pos

theorem units_size (w : ℕ) : (units w).card = Nat.totient (wheel w) := by
  simp only [units,Nat.totient, Nat.coprime_comm]

theorem split_classes (z : ℕ → ℝ) (w Y a : ℕ) :
    periodicCount z rWeight w Y a = normalizer w *
      ∑ r ∈ units w, localCount z w r Y a := by
  unfold localCount
  simp_rw [sum_filter]
  rw [sum_comm,mul_sum]
  unfold periodicCount shifted
  apply sum_congr rfl
  intro m _
  have ht : m % wheel w ∈ units w ↔ m.Coprime (wheel w) := by
    simp [units,Nat.mod_lt _ (wheel_pos w),Nat.coprime_iff_gcd_eq_one]
  simp only [sum_ite_eq,ht]
  have ee : rWeight w m = if m.Coprime (wheel w) then normalizer w else 0 := rfl
  rw [ee]
  split <;> ring

#print axioms split_classes
end Korselt.Almost
