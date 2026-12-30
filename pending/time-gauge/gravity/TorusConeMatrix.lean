import TorusConeField
import TorusConeSupport

/-! # The affine vertex from the three-direction coherent matrix contraction -/
noncomputable section
namespace ADM.Quantum.TorusCone
open TorusSpace Wheeler Filter
open LatticeCharge (Site)
open LatticeTT (freq TT tensor pol projectTT)
open TensorForm (Ray Forward forward_ne)
open ScaleTT (waveTrace waveMomentum)
open LatticeReduced (kineticCubic curvatureCubic dual stiffness)
open EinsteinVertex (vertex angular k₁ k₂ k₃ A₁ A₂ A₃ tt₁ tt₂ tt₃)
open scoped Topology ComplexConjugate
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1400000

open LatticeChart (Coord Inside Input)
variable {S : Finset Site} {s c r : ℝ} {p q k : LatticeTT.Lattice}

variable (b : ScaleTT.Frame) (u : LatticeChart.Chart S s c)

theorem mix_matrix (h : Inside s u.t ((r,0,0) : Input S)) (x y z : Coord S) :
    coupled (fun μ => ScaleTT.matrix b u r μ 0)
      (b.metricDirection x) (b.metricDirection y) (b.metricDirection z) =
      Complex.ofReal (-(Real.exp r / 8) * mix (value b r) x y z) := by
  let M := fun μ => ScaleTT.matrix b u r μ 0
  let f := fun w => ScaleTT.Triple.contraction w M
  have hc (v : Coord S) : f (b.metricDirection v) =
      -(3/4 : ℂ) * ↑(Real.exp r * value b r v) :=
    ScaleTT.triple_matrix_contraction b u h v (waveMomentum b v) (fun _ _ => rfl)
  have hadd (a d : Coord S) : b.metricDirection a + b.metricDirection d =
      b.metricDirection (a+d) := funext fun i => (b.metricDirection_add a d i).symm
  apply mul_left_cancel₀ (by norm_num : (6 : ℂ) ≠ 0)
  rw [← mix_coupled]
  change mix f _ _ _ = _
  simp only [mix,hadd,hc]
  push_cast
  ring

theorem exact_matrix (h : Inside s u.t ((r,0,0) : Input S)) {x y z : Coord S}
    {A B C : Tensor ℝ} (ht : p+q+k = 0) (hp : p ≠ 0) (hq : q ≠ 0) (hk : k ≠ 0)
    (hx : Realizes b r x (packet (tensor p A (Real.pi/2)) (freq p)))
    (hy : Realizes b r y (packet (tensor q B (Real.pi/2)) (freq q)))
    (hz : Realizes b r z (packet (tensor k C (Real.pi/2)) (freq k))) :
    coupled (fun μ => ScaleTT.matrix b u r μ 0)
      (b.metricDirection x) (b.metricDirection y) (b.metricDirection z) =
        Complex.ofReal (-(Real.exp r / 8) * vertexMatched p q k A B C) := by
  rw [mix_matrix b u h,mixed_value hx hy hz,vertexMatched_eq ht hp hq hk]

#print axioms mix_matrix
#print axioms exact_matrix

end ADM.Quantum.TorusCone
