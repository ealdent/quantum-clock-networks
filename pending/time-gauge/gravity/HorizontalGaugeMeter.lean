import HorizontalGaugeScalar

/-! # The bounded metric generator and its exact DeWitt velocity -/
noncomputable section
namespace ADM.MovingGauge.Horizontal
open Filter
open scoped Topology InnerProductSpace Matrix
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 180000
open MeasureTheory Angular Tail
namespace Kinetic
namespace Bounded
open Quantum Quantum.Forced TorusSpace Wheeler Quantum.HJ
set_option maxHeartbeats 1050000
set_option synthInstance.maxSize 2048

def meter (i : I) := compressed (metric.q i i) (entry_pos i)
def scale (z : Q) (i : I) :=
  region.read z ((reciprocal (1+metric.q i i) (plus _ (entry_pos i)))^2)
def push (z : Q) (i : I) := (kernel 1).A z (region.mom z (meter i))
def F (z : Q) (i : I) (x : Point) := atQ z x (metric.q i i)
def vol (z : Q) (x : Point) := atQ z x metric.v

theorem F_pos (z : Q) (i : I) (x : Point) : 0 < F z i x := entry_pos i z x
theorem vol_pos (z : Q) (x : Point) : 0 < vol z x := by
  unfold vol atQ
  rw [AlgHom.comp_apply,read_v]
  exact g_positive z x

theorem scale_eval (z : Q) (i : I) (x : Point) :
    eval x (scale z i) = ((1+F z i x)^2)⁻¹ := by
  change atQ z x (_^2) = _
  rw [map_pow,at_reciprocal,map_add,map_one,inv_pow]
  rfl

theorem meter_momentum (z : Q) (i : I) :
    region.mom z (meter i) = pack (scale z i • (selector i i,(0:R))) := by
  have hs : Sym (scale z i • (selector i i : Tensor R)) := by
    intro j k
    simp only [Pi.smul_apply,selector_sym i i j k]
  apply mom_of_symmetric _ _ _ hs
  intro h hh
  have he : region.velocity z (meter i) (pack h) = scale z i * h.1 i i := by
    apply eval_ext
    intro x
    rw [map_mul,scale_eval]
    change dotQ z x (pack h) (compressed _ _) = _
    rw [dot_compressed,dotQ,velocity_q,project_pack _ hh,unpack_pack,div_eq_mul_inv,mul_comm]
    rfl
  rw [he,Symbol.test,Symbol.contract,Prod.smul_fst,Prod.smul_snd,smul_zero,zero_mul,add_zero,
    scale_pair,pair_selector i i hh]
  rfl

theorem scaled_push (z : Q) (i : I) :
    (unpack (project region.flip (push z i))).1 =
    scale z i • (unpack (project region.flip (field z i))).1 := by
  rw [push,meter_momentum,kernel_A,unpack_pack,Symbol.A_smul]
  have hs := Symbol.A_sym (g z) 1 (selector i i,(0:R)) (selector_sym _ _)
  have ht : Sym (scale z i • (Symbol.A (g z) 1 (selector i i,(0:R))).1) := by
    intro j k
    simp only [Pi.smul_apply,hs j k]
  rw [project_pack _ ht,unpack_pack,field,entry_momentum,kernel_A,unpack_pack,
    project_pack _ hs,unpack_pack]
  rfl

theorem scaled_entry (z : Q) (i : I) (x : Point) :
    dotQ z x (push z i) (metric.q i i) =
    F z i x^2/(2*vol z x*(1+F z i x)^2) := by
  have he : region.velocity z (metric.q i i) (push z i) =
      scale z i * region.velocity z (metric.q i i) (field z i) := by
    rw [velocity_q,scaled_push,velocity_q]; rfl
  have hv := congrArg (eval x) (g z).volume
  rw [map_mul,map_one] at hv
  rw [dotQ,he,entry_rate,map_mul,scale_eval,map_mul,map_mul,map_pow,
    show eval x (half R) = 1/2 from rfl]
  have hf : F z i x = eval x ((g z).q i i) := by unfold F atQ; rw [AlgHom.comp_apply,read_q]
  have hv' : vol z x = eval x (g z).v := by unfold vol atQ; rw [AlgHom.comp_apply,read_v]
  rw [← hv'] at hv
  rw [← hf]
  have h1 := F_pos z i x
  have h2 := vol_pos z x
  field_simp
  linear_combination hv

theorem scaled_volume (z : Q) (i : I) (x : Point) :
    dotQ z x (push z i) metric.v = -F z i x/(4*(1+F z i x)^2) := by
  have he : region.velocity z metric.v (push z i) =
      scale z i * region.velocity z metric.v (field z i) := by
    rw [velocity_v,scaled_push,velocity_v,both_mul,Metric.dv,Metric.dv,
      pair_comm (g z).q,scale_pair,pair_comm _ (g z).q]
    ring
  rw [dotQ,he,volume_rate,map_mul,scale_eval,map_mul,map_neg,map_pow,
    show eval x (half R) = 1/2 from rfl]
  have hf : F z i x = eval x ((g z).q i i) := by unfold F atQ; rw [AlgHom.comp_apply,read_q]
  rw [← hf]
  have h := F_pos z i x
  field_simp
  ring

#print axioms meter_momentum
#print axioms scaled_entry
#print axioms scaled_volume
end Bounded
end Kinetic
end ADM.MovingGauge.Horizontal
