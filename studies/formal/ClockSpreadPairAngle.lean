import Formal.ClockCycleSpreadResult

/-!
One third of a period. Choose the two populations so that stepping around the phase circle gives three mutually unbiased qubit rays.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.SpreadPair
open Readout Resonance Register Offset Apparatus Grouped

open EnergyShell BinaryStates Selection Witness
open CycleProbe (omega changeBasis)
open ExchangeRead (shifted)
open UnitaryAverage (BasisChange)
open CycleSpread (ListOf Profile imag)
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {Z : Type} [Fintype Z] {A B C D X Y : Mat Z}
variable {i j k d n : ℕ} {a b c u v w : ℝ} {s t : ℝ}
variable {α β γ : ℕ → ℝ} {z : ℂ}

def step := 2 * Real.pi / 3

def north := (1 + Real.sqrt 3 / 3)/2
def south := (1 - Real.sqrt 3 / 3)/2
def high := Real.sqrt north
def low := Real.sqrt south

theorem mass : north + south = 1 := by rw [north,south];ring

theorem left : high^2 = north := Real.sq_sqrt (by unfold north;positivity)

theorem right : low^2 = south := by
  apply Real.sq_sqrt
  unfold south
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

theorem third : ToneRead.spin step = omega := by
  have t : step = Real.pi - Real.pi/3 := by unfold step;ring
  apply Complex.ext
  · rw [(ToneRead.components step).1,t,Real.cos_pi_sub,Real.cos_pi_div_three,
      CycleProbe.omega]
    norm_num
  rw [(ToneRead.components step).2,t,Real.sin_pi_sub,Real.sin_pi_div_three,
    CycleProbe.omega]

theorem next : ToneRead.spin (2*step) = conj omega := by
  have e := congrArg (conj : ℂ → ℂ) CycleProbe.primitive.2
  rw [map_mul,starRingEnd_self_apply] at e
  rw [two_mul,ToneRead.add,third,e]

def arc : ℂ := ↑north + ↑south * omega

theorem component : arc = ⟨(1+Real.sqrt 3)/4, (Real.sqrt 3-1)/4⟩ := by
  apply Complex.ext <;>
    simp [arc,north,south,CycleProbe.omega,Complex.mul_re,Complex.mul_im] <;>
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

theorem extremal : arc^3 = ⟨1/4,1/4⟩ := by
  have g := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  rw [component,pow_succ,pow_two]
  apply Complex.ext <;> simp only [Complex.mul_re,Complex.mul_im] <;>
    nlinarith [congrArg (fun x => Real.sqrt 3 * x) g]

end ClockNetwork.SpreadPair
