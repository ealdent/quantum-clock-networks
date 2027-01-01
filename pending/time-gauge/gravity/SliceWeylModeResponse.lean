import SliceWeylModeVacuum
import SliceWeylModeHamilton

/-! # Electric and magnetic response of the actual spacetime metric -/
noncomputable section
namespace ADM.Slice.Tidal.Mode
open Quantum Filter Set
open scoped Real Topology
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 1500000
set_option maxRecDepth 4200

open TorusSpace HJ.Flow
open LatticeTT (Lattice TT freq turn)
open LocalHessian (sine cosine)
variable {c k : ℝ} {p : Lattice} {A : Tensor ℝ}

/-- First-order all-lowered response in conformal coordinates. -/
def response (f : DeSitter.Mode c k) (p : Lattice) (A : Tensor ℝ)
    (r t : ℝ) (y : Point) : Four :=
  fun i j l m => deriv (fun e => spacetimeWeyl f p A r t y e i j l m) 0

/-- First-order Weyl in the metric divided by a². -/
def conformal (f : DeSitter.Mode c k) (p : Lattice) (A : Tensor ℝ)
    (r t : ℝ) (y : Point) : Four := linear (perturbDD f p A r t y)

/-- All four legs in the background orthonormal tetrad. -/
def localWeyl (f : DeSitter.Mode c k) (p : Lattice) (A : Tensor ℝ)
    (r t : ℝ) (y : Point) : Four := (size c t)⁻¹ ^ 4 • response f p A r t y

theorem response_eq (f : DeSitter.Mode c k) (p : Lattice) (hA : Sym A)
    (r t : ℝ) (y : Point) :
    response f p A r t y = size c t ^ 2 • conformal f p A r t y := by
  funext i j l m
  exact (spacetimeWeyl_deriv f p hA r t y i j l m).deriv

theorem localWeyl_eq (f : DeSitter.Mode c k) (p : Lattice) (hA : Sym A)
    (r t : ℝ) (y : Point) :
    localWeyl f p A r t y = (size c t ^ 2)⁻¹ • conformal f p A r t y := by
  rw [localWeyl,response_eq f p hA]
  exact tetrad (size_pos c t).ne' _

/-- A varying tetrad weight multiplies zero at zeroth order. -/
theorem tetrad_weight (f : DeSitter.Mode c k) (p : Lattice) (hA : Sym A)
    (r t : ℝ) (y : Point) (i j l m : Axis) {g : ℝ → ℝ} (hg : DifferentiableAt ℝ g 0) :
    HasDerivAt (fun e => g e * spacetimeWeyl f p A r t y e i j l m)
      (g 0 * response f p A r t y i j l m) 0 := by
  have hw := spacetimeWeyl_deriv f p hA r t y i j l m
  simpa only [spacetimeWeyl_zero,Pi.zero_apply,mul_zero,zero_add,response,hw.deriv]
    using hg.hasDerivAt.mul hw

theorem electric_canonical (f : DeSitter.Mode c (freq p)) (hA : TT p A)
    (r t : ℝ) (y : Point) :
    electric (conformal f p A r t y) =
      ((freq p ^ 2 * f.x t / 2 + hubble c * f.p t / size c t) *
        eval y (sine p r)) • A := by
  rw [conformal,show perturbDD f p A r t y =
      waveDD p A (f.x t) (velocity f t) (acceleration f t)
        (eval y (sine p r)) (eval y (cosine p r)) from rfl,electric_wave hA]
  congr 1
  rw [acceleration,LatticeTT.freq_sq]
  ring

theorem magnetic_canonical (f : DeSitter.Mode c (freq p)) (hA : TT p A)
    (r t : ℝ) (y : Point) :
    magnetic (conformal f p A r t y) =
      (f.p t / size c t ^ 2 * eval y (cosine p r)) • turn p A := by
  rw [conformal,show perturbDD f p A r t y =
      waveDD p A (f.x t) (velocity f t) (acceleration f t)
        (eval y (sine p r)) (eval y (cosine p r)) from rfl,magnetic_wave hA]
  congr 1
  rw [velocity]
  ring

/-- The time-dependent shear in the metric cancels in the tidal field,
leaving the free cosine coordinate of the rotating plane. -/
theorem electric_solution (c : ℝ) (hp : p ≠ 0) (hA : TT p A) (C D r t : ℝ) (y : Point) :
    electric (conformal (DeSitter.solution c (freq p) (LatticeTT.freq_pos hp) C D) p A r t y) =
      (freq p ^ 2 * DeSitter.cosine c (freq p) C D t / (2 * size c t) *
       eval y (sine p r)) • A := by
  rw [electric_canonical _ hA]
  congr 1
  have ha := size_pos c t
  have hk := LatticeTT.freq_pos hp
  simp only [DeSitter.solution,DeSitter.u]
  field_simp
  ring

theorem magnetic_solution (c : ℝ) (hp : p ≠ 0) (hA : TT p A) (C D r t : ℝ) (y : Point) :
    magnetic (conformal (DeSitter.solution c (freq p) (LatticeTT.freq_pos hp) C D) p A r t y) =
      (freq p * DeSitter.sine c (freq p) C D t / (2 * size c t) *
       eval y (cosine p r)) • turn p A := by
  rw [magnetic_canonical _ hA]
  congr 1
  have ha := size_pos c t
  simp only [DeSitter.solution]
  field_simp

#print axioms response_eq
#print axioms localWeyl_eq
#print axioms tetrad_weight
#print axioms electric_canonical
#print axioms magnetic_canonical
#print axioms electric_solution
#print axioms magnetic_solution
end ADM.Slice.Tidal.Mode
