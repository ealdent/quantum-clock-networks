import Formal.ClockSeparableClockSupport

/-!
Under the support condition, every joint off-diagonal entry
changes both halves. Neither local operator can see such
an entry. Balanced populations then give the same local
expectations as the entangled example.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.SeparableClock
open Readout Resonance Register Offset Apparatus Grouped

open ToneRead BinaryStates Selection Witness DualTone ClockTrials
open scoped ComplexConjugate
variable {r s u β t δ ε : ℝ} {p q n : ℕ} {f j : Bool}
variable {I : Type} [Fintype I] {ρ : Mat Joint}
variable {w : I → ℝ} {v : I → Joint → ℂ} {m : ℝ} {z : Bool → ℂ}
variable {a b : Site → ℂ} {σ : I → Mat Joint}

theorem local_values (g : Masked ρ) (M : Operator Site) (i j : Site) :
    (LinearMap.toMatrix' (joined M (0:Operator Site)) * ρ) (i,j) (i,j) =
      M (Meter.ket i) i * ρ (i,j) (i,j) ∧
    (LinearMap.toMatrix' (joined (0:Operator Site) M) * ρ) (i,j) (i,j) =
      M (Meter.ket j) j * ρ (i,j) (i,j) := by
  have b0 : ∀ x : Site, (fun y => if x=y then (1:ℂ) else 0) = Meter.ket x := by
    intro x;funext y;by_cases h : x = y <;> simp [Meter.ket,h]
  constructor
  · rw [supported g _ _ _]
    · simp [joined,Meter.ket];left;rw [b0]
    intro k l _ b
    have a : (fun t => Meter.ket (k,l) (t,j)) = 0 := by funext t; simp [Meter.ket,b]
    simp [joined,a]
  rw [supported g _ _ _]
  · simp [joined,Meter.ket];left;rw [b0]
  intro k l b _
  have a : (fun t => Meter.ket (k,l) (i,t)) = 0 := by funext t; simp [Meter.ket,b]
  simp [joined,a]

theorem trace_eq (M : Operator Joint) (ρ : Mat Joint) :
    BinaryStates.probability M ρ = (LinearMap.toMatrix' M * ρ).trace.re := by
  unfold BinaryStates.probability
  rw [Subsingleton.elim (fun a b : Joint => Classical.propDecidable (a=b))
    (inferInstance : DecidableEq Joint)]

theorem quiet (g : Masked ρ) (d : Flat ρ) : Quiet ρ := by
  intro M
  have b : (∑ i, M (Meter.ket i) i * (1/4 : ℂ)).re = mixed M := by
    simp [mixed,Complex.re_sum,Complex.mul_re,sum_mul,div_eq_mul_inv]
  simp only [trace_eq,Matrix.trace,Matrix.diag_apply,← b]
  constructor
  · rw [Fintype.sum_prod_type]
    apply congrArg Complex.re
    refine sum_congr rfl fun i _ => ?_
    rw [← (d i).1,mul_sum]
    exact sum_congr rfl fun j _ => (local_values g M i j).1
  rw [Fintype.sum_prod_type,sum_comm]
  apply congrArg Complex.re
  refine sum_congr rfl fun i _ => ?_
  rw [← (d i).2,mul_sum]
  exact sum_congr rfl fun j _ => (local_values g M j i).2

theorem blend_masked (w : I → ℝ) (g : ∀ i, Masked (σ i)) : Masked (blend w σ) := by
  intro i j k l
  contrapose
  intro a
  apply not_not.mpr
  rw [blend,Matrix.sum_apply]
  exact sum_eq_zero fun x _ => by
    have e : σ x (i,j) (k,l) = 0 := by
      by_contra e
      exact a (g x i j k l e)
    rw [Matrix.smul_apply,e,smul_zero]

end ClockNetwork.SeparableClock
