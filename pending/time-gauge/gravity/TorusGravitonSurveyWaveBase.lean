import TorusGravitonEdgeFlow
import TorusGravitonWave

/-! # A vacuum launched at any reference offset -/

noncomputable section
namespace ADM.Quantum.Osgood.Pair.Survey
open Real (exp sin cos)
open Edge (aa bb cc dd angle)
set_option maxHeartbeats 1200000

variable {k : ℝ}

/-- Apply the real transfer matrix to the initial complex pair (1,i). -/
def diskQ (k x t : ℝ) : ℂ := (aa k x t : ℂ) + Complex.I * bb k x t
def diskP (k x t : ℝ) : ℂ := (cc k x t : ℂ) + Complex.I * dd k x t
def diskNum (k x t : ℝ) : ℂ := diskQ k x t + Complex.I * diskP k x t
def diskDen (k x t : ℝ) : ℂ := diskQ k x t - Complex.I * diskP k x t

/-- Disk parameter of the propagated vacuum. -/
def disk (k x t : ℝ) : ℂ :=
  (((aa k x t : ℂ) + Complex.I * bb k x t) +
    Complex.I * ((cc k x t : ℂ) + Complex.I * dd k x t)) /
  (((aa k x t : ℂ) + Complex.I * bb k x t) -
    Complex.I * ((cc k x t : ℂ) + Complex.I * dd k x t))

theorem disk_eq (k x t : ℝ) : disk k x t = diskNum k x t / diskDen k x t := rfl

theorem disk_self (k x : ℝ) : disk k x x = 0 := by
  simp [disk,aa,bb,cc,dd,angle]

#print axioms disk_self

end ADM.Quantum.Osgood.Pair.Survey
