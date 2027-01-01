import TorusQuantumModel
import BargmannNeutral

/-! # The residual translations on the physical solution space factor through the torus -/
noncomputable section
namespace ADM.Quantum.TorusQuantum
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site)
open ScaleQuantum Bargmann
open scoped Topology ContDiff ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 970000

variable {S T : Finset Site} {s c r : ℝ}
variable (b : ScaleTT.Frame) (ρ : Width) (hc : c ≠ 0)

open Bargmann.Model

theorem integral_momentum (μ : Occ S) (j : I) : ∃ k : ℤ, momentum μ j = k := by
  induction μ using Multiset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @cons i μ ih =>
    obtain ⟨k,hk⟩ := ih
    rw [momentum_cons,hk]
    rcases i with i|⟨i,a⟩
    · exact ⟨k,zero_add _⟩
    cases a
    · exact ⟨-i.val.1.val j + k, by simp [component,ScaleTT.component]⟩
    · exact ⟨i.val.1.val j + k, by simp [component,ScaleTT.component]⟩

theorem gauge_turns (μ : Occ S) (k : I → ℤ) :
    gaugeCharacter (fun j => 2*Real.pi*(k j:ℝ)) (momentum μ) = 1 := by
  choose m h using integral_momentum μ
  rw [gaugeCharacter]
  have e : (∑ j, 2*Real.pi*(k j:ℝ) * momentum μ j) =
      ((∑ j, k j * m j : ℤ) : ℝ) * (2*Real.pi) := by
    simp only [h,Int.cast_sum,Int.cast_mul,Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e]
  push_cast
  simpa [mul_assoc] using Complex.exp_int_mul_two_pi_mul_I (∑ j, k j * m j)

theorem gauge_period (S : Finset Site) (n : ℕ) (u : Vec ℝ) (k : I → ℤ)
    (ψ : (model b ρ hc S).FullPhysical n) :
    (model b ρ hc S).physicalGauge n (u + fun j => 2*Real.pi*(k j:ℝ)) ψ =
      (model b ρ hc S).physicalGauge n u ψ := by
  refine Window.Physical.ext_iff.mpr fun t _ => ?_
  rw [physicalGauge_apply,physicalGauge_apply]
  ext p
  rw [gauge_apply,gauge_apply,gaugeCharacter_add]
  simp only [model,gauge_turns,mul_one]

#print axioms gauge_turns
#print axioms gauge_period

end ADM.Quantum.TorusQuantum
