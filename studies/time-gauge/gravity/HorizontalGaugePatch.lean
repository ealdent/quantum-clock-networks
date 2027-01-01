import HorizontalGaugeBridge

/-! # A single lapse can be tested in any patch where it is nonzero

The new insertion has a smooth compensating smearing. Each observation
is supported where that smearing times the lapse is exactly one.
-/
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

namespace Patch

variable (N η : R) (z : Q) (i : I)

theorem momentum : region.mom z (region.constant η * meter i) =
    pack ((η * scale z i) • (selector i i,(0:R))) := by
  have hs : Sym ((η * scale z i) • (selector i i : Tensor R)) := by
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
  rw [Region.velocity_mul,Region.velocity_const,zero_mul,zero_add,Region.read_const,he,
    Symbol.test,Symbol.contract,Prod.smul_fst,Prod.smul_snd,smul_zero,zero_mul,add_zero,
    scale_pair,pair_selector i i hh,mul_assoc]
  rfl

def weightedPush := (kernel N).A z (region.mom z (region.constant η * meter i))

theorem packet : ∃ h : Symbol.Field R, Sym h.1 ∧ push z i = pack h ∧
    weightedPush N η z i = pack ((N * η) • h) := by
  let p : Symbol.Field R := (selector i i,0)
  let h := Symbol.A (g z) 1 (scale z i • p)
  have hp : Sym (scale z i • p).1 := by
    intro j k
    simp only [p,Prod.smul_fst,Pi.smul_apply,selector_sym i i j k]
  refine ⟨h,Symbol.A_sym _ _ _ hp,?_,?_⟩
  · rw [push,meter_momentum,kernel_A,unpack_pack]
  · rw [weightedPush,momentum,kernel_A,unpack_pack,Symbol.A_lapse,
      ← smul_smul,Symbol.A_smul _ _ _ η,smul_smul]

def Local (a : L) : Prop :=
  ∀ z (h : Symbol.Field R), Sym h.1 → ∀ (f : R) x,
    dotQ z x (pack (f • h)) a = eval x f * dotQ z x (pack h) a

theorem Local.entry : Local (metric.q i i) := by
  intro z h hh f x
  have hs : Sym (f • h).1 := by
    intro j k
    simp only [Prod.smul_fst,Pi.smul_apply,hh j k]
  rw [dotQ,dotQ,velocity_q,velocity_q,project_pack _ hs,project_pack _ hh,unpack_pack,unpack_pack]
  change eval x (f*h.1 i i) = _
  exact map_mul _ _ _

theorem Local.vol : Local metric.v := by
  intro z h hh f x
  have hs : Sym (f • h).1 := by
    intro j k
    simp only [Prod.smul_fst,Pi.smul_apply,hh j k]
  rw [dotQ,dotQ,velocity_v,velocity_v,project_pack _ hs,project_pack _ hh,unpack_pack,unpack_pack,
    Prod.smul_fst,both_mul,Metric.dv,Metric.dv,pair_comm (g z).q,scale_pair,pair_comm _ (g z).q]
  rw [← map_mul]
  congr 1
  ring

theorem Local.add {a b : L} (ha : Local a) (hb : Local b) : Local (a+b) := by
  intro z h hh f x
  rw [dot_add,dot_add,ha z h hh,hb z h hh,mul_add]

theorem Local.mul {a b : L} (ha : Local a) (hb : Local b) : Local (a*b) := by
  intro z h hh f x
  rw [dot_mul,dot_mul,ha z h hh,hb z h hh]
  ring

theorem Local.one : Local 1 := by
  intro z h hh f x
  rw [dot_one,dot_one,mul_zero]

theorem Local.num (t : ℝ) : Local (num t) := by
  intro z h hh f x
  rw [dot_num,dot_num,mul_zero]

theorem Local.inv {a : L} (ha : Local a) (hp : Positive a) : Local (reciprocal a hp) := by
  intro z h hh f x
  rw [dot_reciprocal,dot_reciprocal,ha z h hh]
  ring

theorem Local.denom {a : L} (ha : Local a) (t : ℝ) (ht : 0 < t) : Local (denom t ht a) :=
  (Local.one.add ((Local.num t).mul (ha.mul ha))).inv _

theorem Local.label (k : Kind) : Local (label i k) := by
  have hq := Local.entry i
  have hu : Local (first i) :=
    Local.vol.mul (((hq.inv (entry_pos i)).add (Local.num 6)).add ((Local.num (-3)).mul hq))
  cases k with
  | denom => exact hu.denom 1 zero_lt_one
  | numer => exact hu.mul (hu.denom 1 zero_lt_one)
  | still =>
    have hb := (Local.vol.mul Local.vol).mul hq
    exact hb.mul ((Local.one.add hb).inv (plus _ (by
      intro z x
      simp only [map_mul]
      exact mul_pos (mul_pos (vol_pos z x) (vol_pos z x)) (F_pos z i x))))
  | target n =>
    have hy := Local.vol.mul (Local.one.add ((Local.num (-1)).mul hq))
    exact hy.mul (hy.denom (decay n) (decay_pos n))

theorem rate (k : Kind) :
    region.velocity z (label i k) (weightedPush N η z i) =
      (N * η) * region.velocity z (label i k) (push z i) := by
  obtain ⟨h,hh,hp,hw⟩ := packet N η z i
  rw [hp,hw]
  apply eval_ext
  intro x
  rw [map_mul]
  exact Local.label i k z h hh (N * η) x

#print axioms momentum
#print axioms rate
end Patch
end Bounded
end Kinetic
end ADM.MovingGauge.Horizontal
