import GowdyHistoryShift

/-! # A history constraint induced by a two-time unitary

The frame at reference time zero conjugates ordinary translations to
joint transformations of the clock label and fibre. No stationary
generator or common Hamiltonian domain is assumed. -/
noncomputable section
namespace ADM.Gowdy.History
open MeasureTheory Filter
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1000000

structure Dynamics (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  U : ℝ → ℝ → Op E
  self : ∀ r x, U r r x = x
  comp : ∀ r s t x, U s t (U r s x) = U r t x
  joint : Continuous (fun z : ℝ × ℝ × E => U z.1 z.2.1 z.2.2)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

section Multiplier
variable (A : ℝ → Op E) (ha : Continuous (fun p : ℝ × E => A p.1 p.2))
include ha in
private theorem fibre_mem (x : Kin E) : MemLp (fun s => A s (x s)) 2 (volume : Measure ℝ) :=
  (Lp.memLp x).of_le (ha.comp_stronglyMeasurable
    (stronglyMeasurable_id.prodMk (Lp.stronglyMeasurable x))).aestronglyMeasurable
    (ae_of_all _ fun s => ((A s).norm_map _).le)

private def lift (x : Kin E) : Kin E := (fibre_mem A ha x).toLp _

private theorem lift_ae (x : Kin E) : ⇑(lift A ha x) =ᵐ[volume] fun s => A s (x s) :=
  (fibre_mem A ha x).coeFn_toLp

private def fibre : Kin E →ₗᵢ[ℂ] Kin E where
  toFun := lift A ha
  map_add' x y := by
    apply Lp.ext
    filter_upwards [lift_ae A ha (x+y),lift_ae A ha x,lift_ae A ha y,Lp.coeFn_add x y,
      Lp.coeFn_add (lift A ha x) (lift A ha y)] with s hz hx hy h h'
    simp only [hz,h,h',Pi.add_apply,hx,hy,map_add]
  map_smul' c x := by
    apply Lp.ext
    filter_upwards [lift_ae A ha (c • x),lift_ae A ha x,Lp.coeFn_smul c x,
      Lp.coeFn_smul c (lift A ha x)] with s hz hx h h'
    simp only [hz,h,h',Pi.smul_apply,hx,map_smul,RingHom.id_apply]
  norm_map' x := by
    change ‖lift A ha x‖ = ‖x‖
    rw [Lp.norm_def,Lp.norm_def]
    congr 1
    apply eLpNorm_congr_norm_ae
    filter_upwards [lift_ae A ha x] with s hs
    rw [hs,LinearIsometryEquiv.norm_map]

end Multiplier

namespace Dynamics
variable (D : Dynamics E)

private theorem joint_out : Continuous (fun p : ℝ × E => D.U 0 p.1 p.2) :=
  D.joint.comp (continuous_const.prodMk continuous_id)

private theorem joint_in : Continuous (fun p : ℝ × E => D.U p.1 0 p.2) :=
  D.joint.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))

def frame : Op (Kin E) where
  __ := fibre (D.U 0) D.joint_out
  invFun := lift (fun s => D.U s 0) D.joint_in
  left_inv x := by
    change lift (fun s => D.U s 0) D.joint_in (lift (D.U 0) D.joint_out x) = x
    apply Lp.ext
    filter_upwards [lift_ae (fun s => D.U s 0) D.joint_in (lift (D.U 0) D.joint_out x),lift_ae (D.U 0) D.joint_out x]
      with s h g
    rw [h,g,D.comp,D.self]
  right_inv x := by
    change lift (D.U 0) D.joint_out (lift (fun s => D.U s 0) D.joint_in x) = x
    apply Lp.ext
    filter_upwards [lift_ae (D.U 0) D.joint_out (lift (fun s => D.U s 0) D.joint_in x),lift_ae (fun s => D.U s 0) D.joint_in x]
      with s h g
    rw [h,g,D.comp,D.self]

theorem frame_ae (x : Kin E) : ⇑(D.frame x) =ᵐ[volume] fun s => D.U 0 s (x s) :=
  lift_ae (D.U 0) D.joint_out x

theorem back_ae (x : Kin E) : ⇑(D.frame.symm x) =ᵐ[volume] fun s => D.U s 0 (x s) :=
  lift_ae (fun s => D.U s 0) D.joint_in x

def W (a : ℝ) : Op (Kin E) := D.frame.symm.trans ((shift a).trans D.frame)

theorem W_apply (a : ℝ) (x : Kin E) : D.W a x = D.frame (shift a (D.frame.symm x)) := rfl

theorem W_ae (a : ℝ) (x : Kin E) :
    ⇑(D.W a x) =ᵐ[volume] fun s => D.U (s-a) s (x (s-a)) := by
  rw [W_apply]
  filter_upwards [D.frame_ae (shift a (D.frame.symm x)),shift_ae a (D.frame.symm x),
    (measurePreserving_sub_right volume a).quasiMeasurePreserving.ae (D.back_ae x)] with s h g k
  rw [h,g,k,D.comp]

theorem back_W (a : ℝ) (x : Kin E) : D.frame.symm (D.W a x) = shift a (D.frame.symm x) := by
  rw [W_apply,LinearIsometryEquiv.symm_apply_apply]

theorem W_zero (x : Kin E) : D.W 0 x = x := by
  rw [W_apply,shift_zero,LinearIsometryEquiv.apply_symm_apply]

theorem W_add (a b : ℝ) (x : Kin E) : D.W (a+b) x = D.W a (D.W b x) := by
  rw [W_apply,W_apply,back_W,shift_add]

theorem W_joint : Continuous (fun p : ℝ × Kin E => D.W p.1 p.2) := by
  have hc : Continuous (fun p : ℝ × Kin E => (p.1,D.frame.symm p.2)) :=
    continuous_fst.prodMk (D.frame.symm.continuous.comp continuous_snd)
  simpa only [W_apply,Function.comp_def] using D.frame.continuous.comp (shift_joint.comp hc)

theorem invariant_zero (x : Kin E) (hx : ∀ a, D.W a x = x) : x = 0 := by
  apply D.frame.symm.injective
  rw [map_zero]
  exact shift_invariant_zero _ fun a => by rw [← D.back_W,hx]

#print axioms frame
#print axioms W_ae
#print axioms W_add
#print axioms W_joint
#print axioms invariant_zero
end Dynamics
end ADM.Gowdy.History
