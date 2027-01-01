import TorusQuantumModel
import LatticeChartOrigin

/-! # The exact neutral diagonal shear sector of the spatially finite chart -/
noncomputable section
namespace ADM.Quantum.TorusShearVac
open TorusSpace Wheeler Filter
open LatticeCharge (Site)
open TorusModuli (Input Inside Chart Hom)
open TorusQuantum (Width Mode Occ)
open Bargmann
open scoped Topology ContDiff ComplexConjugate
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1200000

open LatticeLift (kin)
open LatticeChart (shifted)
variable {S : Finset Site} {c s r x y : ℝ}

def shear (x : ℝ) : Hom := Pi.single 0 (Real.sqrt 2 * x)

def line (S : Finset Site) (r x y : ℝ) : Input S :=
  (r,(shear x,0),(shear y,0))

@[simp] theorem shear_zero : shear 0 = 0 := by simp [shear]

@[simp] theorem line_zero (S : Finset Site) (r : ℝ) : line S r 0 0 = (r,0,0) := by
  rw [line,shear_zero]; rfl

theorem orbit_line (v : Point) (r x y : ℝ) :
    TorusQuantum.action v (line S r x y) = line S r x y := by
  have e : LatticeChart.orbit v (0 : LatticeChart.Coord S) = 0 := by
    funext i b
    simp [LatticeChart.orbit,LatticeCharge.rotate,LatticeChart.extend]
  simp only [TorusQuantum.action,TorusQuantum.orbit,line,e]

theorem line_field (x : ℝ) :
    TorusModuli.field ((shear x,0) : TorusModuli.Coord S) = TorusModuli.uniform (shear x) := by
  rw [TorusModuli.field,LatticeChart.field_zero,add_zero]

theorem line_pair (x y : ℝ) :
    TorusModuli.coordPair ((shear y,0) : TorusModuli.Coord S) (shear x,0) = 2*x*y := by
  rw [← TorusModuli.field_pair,line_field,line_field,TorusModuli.uniform_pair]
  simp [shear,Pi.single_apply]
  linear_combination x*y*(Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2))

def blocks (t x : ℝ) : Tensor R :=
  t • (delta : Tensor R) + TorusModuli.uniform (shear x)

def entries (t x : ℝ) : Tensor ℝ :=
  ![![t+x,0,0],![0,t-x,0],![0,0,t]]

theorem blocks_eval (t x : ℝ) (u : Point) (i j : I) :
    eval u (blocks t x i j) = entries t x i j := by
  fin_cases i <;> fin_cases j <;>
    simp [blocks,entries,TorusModuli.uniform,TorusModuli.matrix,shear,delta] <;>
    ring_nf <;> simp [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] <;> ring

theorem blocks_constant (t x : ℝ) (i j l : I) : chart.d l (blocks t x i j) = 0 := by
  simp only [blocks,Pi.add_apply,Pi.smul_apply,map_add,Derivation.map_smul,
    (TorusModuli.uniform_probe _).constant,add_zero]
  simp [delta,apply_ite]

theorem zero_ricci (z : Q) (he : (g z).q = blocks 1 x) : (g z).ric = 0 := by
  have hg : (g z).G = 0 := by
    change levi chart (g z).q (g z).b = 0
    rw [he]
    funext i j k
    simp [levi,firstKind,blocks_constant]
  have hr : ricci chart (g z).G = 0 := by
    rw [hg]
    funext i j
    simp [ricci,jac,dT,trace,diag,slice,zero_act,Finset.sum_apply]
  rw [Metric.ric,hr,pair_zero]

variable (u : TorusModuli.Chart S s c)
variable (h : Inside s u.t (line S r x y))
include h

theorem line_vacuum :
    LatticeExact.Vacuum c (u.z (line S r x y)) (u.W (line S r x y)) := by
  apply (u.vacuum_iff h).mpr
  funext j
  simp [TorusModuli.moment,TorusModuli.waves_apply,line,LatticeChart.moment,LatticeCharge.charge,
    LatticeCharge.angular,LatticeChart.extend]

theorem line_metric : (g (u.core (line S r x y))).q = blocks 1 x := by
  rw [u.metric h,line,blocks,one_smul,line_field]

theorem line_isotropic : ∃ t : ℝ, u.Z (line S r x y) = t • (delta : Tensor R) := by
  apply (u.complement _).isotropic
  intro v
  simpa only [orbit_line] using TorusQuantum.orbit_Z u v h (by rwa [orbit_line])

#print axioms line_vacuum
#print axioms line_isotropic
#print axioms zero_ricci

end ADM.Quantum.TorusShearVac
