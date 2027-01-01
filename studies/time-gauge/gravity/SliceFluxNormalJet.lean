import SliceFluxNormalRoot

/-! # Actual derivatives for normal deformation with the marked lapse held fixed -/
noncomputable section
namespace ADM.Slice.GraphFlux.ProperNormal
open Filter Set TorusSpace
open scoped Topology ContDiff Real
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 1200000
open Quantum

set_option synthInstance.maxSize 3600
set_option maxRecDepth 3900

variable {T : R}


/-- First variation of the vertical factor for a proper deformation M.
W' is the time derivative of W evaluated on the starting graph. -/
def dVertical (T W W' M : R) :=
  (W' * b T W M) * root T - temporal T W * adv (normal T) (b T W M)

def dTemporal (T W W' M : R) :=
  (W' * b T W M) * invRoot T + W * (invRoot T^3 * adv (normal T) (b T W M))

def db (T W W' M N : R) :=
  dVertical T W W' M * N - verticalFactor T W * adv (v T W M) N

def dv (T W W' M N : R) (i : I) :=
  (dTemporal T W W' M * N - temporal T W * adv (v T W M) N) * normal T i +
    temporal T W * N * chart.d i (b T W M)

/-- The graph moves vertically. The multiplier W is sampled along it.
A fixed marked lapse is pushed forward to the current graph coordinates. -/
structure Tangent (T W W' M N : R) (U A J : ℝ → R) : Prop where
  graph : U 0 = T
  scale : A 0 = W
  lapse : J 0 = N
  graphJet : JetVariation U (b T W M)
  scaleJet : JetVariation A (W' * b T W M)
  lapseJet : JetVariation J (-(adv (v T W M) N))

variable {W W' M N : R} {U A J : ℝ → R}

theorem Tangent.vertical_jet (q : Tangent T W W' M N U A J) (h : Spacelike T) :
    JetVariation (fun s => b (U s) (A s) (J s)) (db T W W' M N) := by
  have hp := (q.scaleJet.mul (root_jet (show Spacelike (U 0) by rw [q.graph]; exact h) q.graphJet)).mul q.lapseJet
  rw [q.graph,q.scale,q.lapse] at hp
  unfold b verticalFactor
  convert hp using 1
  unfold db dVertical temporal verticalFactor b
  ring

theorem Tangent.spatial_jet (q : Tangent T W W' M N U A J) (h : Spacelike T) (i : I) :
    JetVariation (fun s => v (U s) (A s) (J s) i) (dv T W W' M N i) := by
  have hp := ((q.scaleJet.mul (invRoot_jet (show Spacelike (U 0) by rw [q.graph]; exact h)
    q.graphJet)).mul q.lapseJet).mul (q.graphJet.d i)
  rw [q.graph,q.scale,q.lapse] at hp
  unfold v temporal normal
  convert hp using 1
  unfold dv dTemporal temporal normal
  ring

def deformHeight (T W M : R) (s : ℝ) := T + s • b T W M
def deformScale (T W W' M : R) (s : ℝ) := W + s • (W' * b T W M)
def deformLapse (T W M N : R) (s : ℝ) := N + s • (-(adv (v T W M) N))

theorem affine (T W W' M N : R) :
    Tangent T W W' M N (deformHeight T W M) (deformScale T W W' M) (deformLapse T W M N) :=
  ⟨by rw [deformHeight,_root_.zero_smul,add_zero],
   by rw [deformScale,_root_.zero_smul,add_zero],
   by rw [deformLapse,_root_.zero_smul,add_zero],
   JetVariation.line _ _,JetVariation.line _ _,JetVariation.line _ _⟩

theorem db_deriv (h : Spacelike T) (W W' M N : R) (x : Point) :
    HasDerivAt (fun s => eval x (b (deformHeight T W M s) (deformScale T W W' M s)
      (deformLapse T W M N s))) (eval x (db T W W' M N)) 0 :=
  ((affine T W W' M N).vertical_jet h).base.pointwise x

theorem dv_deriv (h : Spacelike T) (W W' M N : R) (i : I) (x : Point) :
    HasDerivAt (fun s => eval x (v (deformHeight T W M s) (deformScale T W W' M s)
      (deformLapse T W M N s) i)) (eval x (dv T W W' M N i)) 0 :=
  ((affine T W W' M N).spatial_jet h i).base.pointwise x

#print axioms Tangent.vertical_jet
#print axioms Tangent.spatial_jet
#print axioms db_deriv
#print axioms dv_deriv
end ADM.Slice.GraphFlux.ProperNormal
