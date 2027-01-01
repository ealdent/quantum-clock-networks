import TorusHelixCorrection

/-! # Closure under the full nonlinear momentum equation -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Helix
open TorusSpace Filter Set Finset
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1300000

variable {s c : ℝ} {u : Atlas s c} {d : State} {z : Q}
  {A B : Tensor R} {x y : R}

open TorusMetric
open TorusModuli.Hamilton (motion)
open TorusModuli.Hamilton.Force (correction rate_parts)
open Spacetime (leaf Leaf)
open LatticeLift (field_pair packT)

private theorem zero_shift (P : Tensor R) : ADM.momentumRate chart 0 P = 0 := by
  funext i j
  simp [ADM.momentumRate,up,flow,Electric.Chart.div,Electric.Chart.dir,act,transpose,jac]

theorem Scalar.neg (hx : Scalar x) : Scalar (-x) := by
  simpa only [zero_sub] using scalar_zero.sub hx

theorem scalar_two : Scalar (2:R) := by
  rw [← one_add_one_eq_two]
  exact scalar_one.add scalar_one

namespace Prepared
variable {y : Params} (h : Prepared u y) (b : Gauge u)
include h

theorem leaf_vacuum : (leaf b (lift y)).Vacuum (3*c^2/16) := by
  have hv := vacuum h.ball
  exact ⟨hv.vanish,hv.rho,hv.potential,hv.energy,hv.divergence⟩

theorem curvature_part : Shape (leaf b (lift y)).D := by
  let f := leaf b (lift y)
  have hn : Scalar f.N := (h.lapse_shift b).1
  have hg : grad chart f.N = 0 := funext hn.spatial
  have hh : f.Hess = 0 := by
    rw [Leaf.Hess,hg]
    funext i j; simp [jac,lowerConn]
  change Shape f.D
  rw [Leaf.D,hh,smul_zero]
  exact shape_zero.sub (shape_ricci (metric_shape h.ball))

theorem physical_force :
    Shape ((b.N (lift y)) • (leaf b (lift y)).force (constR R (3*c^2/16))) := by
  let f := leaf b (lift y)
  have hq : Shape f.m.q := metric_shape h.ball
  have hv : Scalar f.m.v := scalar_v (metric_shape h.ball)
  have hw : Scalar f.m.w := scalar_w (metric_shape h.ball)
  have hi : Shape f.m.b := shape_inverse (metric_shape h.ball)
  have hp : Shape f.w.P := h.physical
  have ht : Scalar (f.m.tau f.w) := hq.pair hp
  have ha : Shape (act f.A f.w.P) := by
    rw [f.AP]
    exact ((hp.both hq).sub (hp.smul (scalar_half.mul ht))).smul hw
  have hd : Shape f.D := h.curvature_part b
  have he : Scalar f.d := hi.pair hd
  have hl : Scalar (constR R (3*c^2/16)) := scalar_const _
  exact ((ha.smul scalar_two.neg).add
    (((hi.both hd).sub (hi.smul (he.add (scalar_two.mul hl)))).smul hv)).smul (h.lapse_shift b).1

set_option maxRecDepth 4000 in
theorem shifted_force : Shape (b.momentum (lift y)) := by
  let d := lift y
  let T := b.N (lift y) • (leaf b (lift y)).force (constR R (3*c^2/16)) -
    correction c (u.z (lift y)) (motion (u.z (lift y)) (b.N (lift y))
      (b.shift (lift y)) (u.W (lift y)).P)
  have hh := h.physical_force b
  have hc := correction_shape c (metric_shape h.ball) (h.direction b)
  have hs : Shape T := by exact hh.sub hc
  have he (B : Tensor R) (hb : Sym B) :
      avg (pair (b.momentum d) B) = avg (pair T B) := by
    rw [Gauge.momentum,rate_parts _ _ _ _ _ _ hb]
    have hz (P : Tensor R) : ADM.momentumRate chart (b.shift d) P = 0 := by
      rw [show b.shift d = 0 from (h.lapse_shift b).2,zero_shift]
    rw [hz,zero_pair,map_zero,add_zero]
    unfold T
    rw [sub_pair,map_sub]
    exact congrArg (· - _) ((h.leaf_vacuum b).balance hb).symm
  let D := b.momentum d - T
  have hd : Sym D := fun i j => congrArg₂ (· - ·) (b.sym d i j) (hs.sym i j)
  have h0 : avg (pair D D) = 0 := by
    change avg (pair (b.momentum d - T) D) = 0
    rw [sub_pair,map_sub,he D hd,sub_self]
  have hz : packT D = 0 := by
    by_contra hne
    exact (LatticeTT.fields_positive hne).ne' ((field_pair D D).trans h0)
  have hf : b.momentum d = T := sub_eq_zero.mp (congrArg (fun v => (unpack v).1) hz)
  exact hf.symm ▸ hs

theorem canonical : Shape (b.canonicalMomentum (lift y)) := by
  have hp : Shape (frame (lift y).2.2) := ⟨_,_,_,frame_put y.2.2⟩
  exact ((h.shifted_force b).scale _).add (hp.scale _)

end Prepared
#print axioms Prepared.physical_force
#print axioms Prepared.shifted_force
#print axioms Prepared.canonical

end ADM.Quantum.TorusAtlas.Helix
