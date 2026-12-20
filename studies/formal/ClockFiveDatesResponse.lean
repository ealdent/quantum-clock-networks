import Formal.ClockFiveDatesSequel

/-!
For mirror products the two rotation expectations change by conjugation. Their imaginary parts contribute with opposite signs to the equal-prior advantage.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.FiveDates
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open BinarySign (op mat)
open CycleProbe (omega)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {U V : Mat X} {x y : X → ℂ} {z w : ℂ}
variable {f g : ℕ → X → ℂ} {a b : ℝ} {n m i j k t d : ℕ}

def phase (U : Mat X) (x : X → ℂ) := dot x (U *ᵥ x)
def bonus (U V : Mat X) (x : X → ℂ) := phase V (neutral U x)

theorem response (h : Third U) (z : ℂ) (x : X → ℂ) :
    mean (op (sector U z)) x = (weight x + 2*(z * phase U x).re)/3 := by
  change (dot x (sector U z *ᵥ x)).re = _
  rw [sector,← h.adj,Matrix.smul_mulVec,Matrix.add_mulVec,Matrix.add_mulVec,Matrix.one_mulVec,
    Matrix.smul_mulVec,Matrix.smul_mulVec,dot_scale_r,dot_add_r,dot_add_r,dot_scale_r,dot_scale_r,
    dot_self,RayFrame.adjoint,← map_mul,phase]
  generalize z * dot x (U *ᵥ x) = r
  norm_num [Complex.mul_re,Complex.mul_im]
  ring

theorem remaining (h : Third U) (x : X → ℂ) :
    weight (neutral U x) = (weight x + 2 * (phase U x).re)/3 := by
  have p := CycleProbe.projection (hermitian h 1) (projects h CycleProbe.plain)
  change weight (op (sector U 1) x) = _
  rw [← p.probability,response h,one_mul]

theorem gain (h : Third U) (k : Third V) (u : weight x = weight y)
    (r : phase U y = conj (phase U x)) (s : bonus U V y = conj (bonus U V x)) :
    (mean (op (sequel U V)) x + 1 - mean (op (sequel U V)) y)/2 =
      1/2 + ((phase U x).im - (bonus U V x).im) / Real.sqrt 3 := by
  rw [split h,split h,response h,response k,response h,response k,remaining h,remaining h,
    ← bonus,← bonus,u,r,s]
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im,CycleProbe.omega]
  have l := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  field_simp
  linear_combination 6 * ((phase U x).im - (bonus U V x).im) * l

end ClockNetwork.FiveDates
