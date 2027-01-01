import TorusSpacetimeVariation
import TorusSpacetimeForce

/-! # Equations for the mixed momentum and expansion in the moving frame -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Spacetime
open TorusSpace Filter Set Finset
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1100000


namespace Leaf
variable (f : Leaf) (Λ : R)

def qRate : Tensor R :=
  (2:R) • f.K + act f.J f.m.q + act f.m.q (transpose f.J)

def pRate : Tensor R :=
  f.force Λ + diag f.J • f.w.P - (act (transpose f.J) f.w.P + act f.w.P f.J)

def lRate : Tensor R :=
  f.m.v • (act f.m.b f.D - (f.d+2*Λ) • delta) +
    diag f.J • f.L + act f.L (transpose f.J) - act (transpose f.J) f.L

def aRate : Tensor R :=
  act f.m.b f.D + Λ • delta - f.S • f.A +
    act f.A (transpose f.J) - act (transpose f.J) f.A

def kRate : Tensor R :=
  f.D + Λ • f.m.q - f.S • f.K + (2:R) • act f.K f.A +
    act f.J f.K + act f.K (transpose f.J)

theorem prod : act (f.pRate Λ) f.m.q + act f.w.P f.qRate = f.lRate Λ := by
  have h₁ : act (ADM.both f.m.b f.D) f.m.q = act f.m.b f.D := by
    rw [both_act,sym_transpose f.m.sb,act_assoc,act_assoc,f.m.inverse,act_delta]
  have h₂ : act f.w.P f.K = act f.A f.L := by
    rw [f.commute,K,L,act_assoc]
  rw [pRate,qRate,lRate,force,sub_act,add_act,add_act,scale_act,scale_act,
    scale_act,sub_act,h₁,scale_act,f.m.inverse,add_act,
    act_add,act_add,act_scale,h₂,← act_assoc f.w.P f.m.q]
  have h₃ : (-2:R) • act f.A f.L + (2:R) • act f.A f.L = 0 := by
    rw [← add_smul,neg_add_cancel,zero_smul]
  rw [act_assoc f.A,act_assoc (transpose f.J),act_assoc f.w.P f.J]
  change (-2:R) • act f.A f.L + _ + _ - (_ + _) + (_ + _ + _) = _
  rw [show (-2:R) • act f.A f.L = -((2:R) • act f.A f.L) from eq_neg_of_add_eq_zero_left h₃]
  unfold L
  abel

theorem trace_rate : diag (f.lRate Λ) =
    -(2*f.m.v*(f.d+3*Λ)) + diag f.J * diag f.L := by
  rw [lRate,diag_minus,diag_plus,diag_plus,diag_scale,diag_minus,diag_scale,
    diag_scale,diag_unit,diag_pair _ f.D_sym,diag_cyclic f.L]
  unfold d
  ring

theorem mixed_rate :
    (-(f.S + diag f.J) * f.m.w) • (f.L - (half R * diag f.L) • delta) +
      f.m.w • (f.lRate Λ - (half R * diag (f.lRate Λ)) • delta) = f.aRate Λ := by
  rw [f.trace_rate,aRate,A,lRate,act_scale,scale_act,act_sub,sub_act,scale_act,act_scale,
    delta_act,act_delta]
  funext i j
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply]
  apply eval_ext
  intro x
  have he := congrArg (eval x) f.m.volume
  simp only [map_mul,map_neg,map_add,map_sub,map_ofNat,map_one,
    show eval x (half R) = 1/2 from rfl] at he ⊢
  linear_combination (eval x (act f.m.b f.D i j) + eval x Λ * eval x (delta i j)) * he

theorem lower_rate :
    act f.qRate f.A + act f.m.q (f.aRate Λ) = f.kRate Λ := by
  rw [qRate,aRate,kRate,add_act,add_act,scale_act,act_sub,act_add,act_sub,act_add,
    act_scale,act_scale,act_delta,← act_assoc f.m.q f.m.b,f.m.reverse,delta_act]
  simp only [K,act_assoc]
  abel

end Leaf

/-- The canonical equations for the physical momentum in a moving frame.
No curvature projection or second-fundamental-form equation is assumed. -/
structure Evolution (F : ℝ → Leaf) (Λ : R) : Prop where
  metric : Mat (F 0) (fun t => (F t).m.q) (F 0).qRate
  momentum : Mat (F 0) (fun t => (F t).w.P) ((F 0).pRate Λ)
  reciprocal : Normal (F 0) (fun t => (F t).m.w) (-((F 0).S + diag (F 0).J) * (F 0).m.w)
  volume : Normal (F 0) (fun t => (F t).m.v) (((F 0).S + diag (F 0).J) * (F 0).m.v)

namespace Evolution
variable {F : ℝ → Leaf} {Λ : R} (h : Evolution F Λ)
include h

theorem mixed : Mat (F 0) (fun t => (F t).L) ((F 0).lRate Λ) := by
  rw [← Leaf.prod]
  exact h.momentum.mul h.metric

theorem shape : Mat (F 0) (fun t => (F t).A) ((F 0).aRate Λ) := by
  have e := (h.mixed.sub (Mat.delta.scale h.mixed.tr.half_mul)).scale h.reciprocal
  simp only [smul_zero,add_zero] at e
  rw [← Leaf.mixed_rate]
  exact e

theorem expansion :
    Normal (F 0) (fun t => (F t).S) ((F 0).d + 3*Λ - (F 0).S^2) := by
  have e := h.shape.tr
  rw [Leaf.aRate,diag_minus,diag_plus,diag_minus,diag_plus,diag_scale,diag_unit,diag_scale,
    diag_pair _ (F 0).D_sym,diag_cyclic (F 0).A] at e
  convert e using 1
  unfold Leaf.d Leaf.S
  ring

theorem extrinsic : Mat (F 0) (fun t => (F t).K) ((F 0).kRate Λ) := by
  rw [← Leaf.lower_rate]
  exact h.metric.mul h.shape

end Evolution

#print axioms Evolution.shape
#print axioms Evolution.expansion
#print axioms Evolution.extrinsic

end ADM.Quantum.TorusAtlas.Spacetime
