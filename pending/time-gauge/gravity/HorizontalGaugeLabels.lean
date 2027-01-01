import HorizontalGaugeKinetic
import ForcedLower

/-! # Two families of actual local ADM labels

The symbol pairing with the integrated covariant entry translates
one set of smears by their means and fixes the other set. These
identities use the existing off-shell kinetic symbol. -/
noncomputable section
namespace ADM.MovingGauge.Horizontal
open Filter
open scoped Topology InnerProductSpace Matrix
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 180000
open MeasureTheory Angular Tail
namespace Kinetic

open Quantum Quantum.Forced TorusSpace Wheeler Quantum.HJ
set_option maxHeartbeats 1050000
set_option synthInstance.maxSize 2048

theorem entry_momentum (z : Q) (i : I) :
    region.mom z (metric.q i i) = pack (selector i i,(0:R)) := by
  apply mom_of_symmetric _ _ _ (selector_sym _ _)
  intro h hs
  rw [velocity_q,project_pack _ hs,unpack_pack,Symbol.test,Symbol.contract,
    zero_mul,add_zero,pair_selector i i hs]
  rfl

def field (z : Q) (i : I) := (kernel 1).A z (region.mom z (metric.q i i))

theorem variation (z : Q) (i : I) :
    (unpack (project region.flip (field z i))).1 = velocity (g z) 1 i := by
  rw [field,entry_momentum,kernel_A,unpack_pack,
    project_pack _ (Symbol.A_sym _ _ _ (selector_sym _ _)),unpack_pack]
  rfl

theorem entry_rate (z : Q) (i : I) :
    region.velocity z (metric.q i i) (field z i) =
      (g z).w * half R * (g z).q i i ^ 2 := by
  rw [velocity_q,variation,diagonal,one_mul]

theorem volume_rate (z : Q) (i : I) :
    region.velocity z metric.v (field z i) = -(half R)^2 * (g z).q i i := by
  rw [velocity_v,variation,volume_change]
  ring

theorem entry_pos (i : I) (z : Q) (x : Point) :
    0 < eval x (region.read z (metric.q i i)) := by
  rw [read_q]
  have nz : (Pi.single i (1:ℝ) : I → ℝ) ≠ 0 := by
    intro e
    have h := congrFun e i
    simp at h
  have h := (positive_definite z x).2 _ nz
  rw [Matrix.mulVec_single_one,← Pi.single_star,star_one,single_dotProduct,one_mul] at h
  exact h

def shifted (i : I) : L :=
  metric.v * (region.invRoot (metric.q i i) (entry_pos i))^2

def still (i : I) : L := metric.v * metric.v * metric.q i i

theorem shifted_mul (i : I) : shifted i * metric.q i i = metric.v := by
  apply region.extForm
  intro z
  apply eval_ext
  intro x
  simp only [shifted,map_mul,map_pow]
  rw [Region.read_root,
    Density.root_eval (entry_pos i z),inv_pow,Real.sq_sqrt (entry_pos i z x).le,
    mul_assoc,inv_mul_cancel₀ (entry_pos i z x).ne',mul_one]

theorem read_shifted (i : I) (z : Q) (x : Point) :
    eval x (region.read z (shifted i)) = U (eval x (g z).v) (eval x ((g z).q i i)) := by
  have he := congrArg (fun a => eval x (region.read z a)) (shifted_mul i)
  have hp := entry_pos i z x
  rw [read_q] at hp
  rw [U,eq_div_iff hp.ne']
  simpa only [map_mul,read_v,read_q] using he

theorem shifted_rate (z : Q) (i : I) :
    region.velocity z (shifted i) (field z i) = (-3/4:ℝ) • (1 : R) := by
  have e := congrArg (fun a => region.velocity z a (field z i)) (shifted_mul i)
  simp only [Region.velocity_mul,entry_rate,read_q,volume_rate] at e
  apply eval_ext
  intro x
  have h := congrArg (eval x) e
  have hv := congrArg (eval x) (g z).volume
  have hp := entry_pos i z x
  rw [read_q] at hp
  simp only [map_mul,map_smul,map_one,map_pow,map_add,map_neg,smul_eq_mul,read_shifted,U] at h hv ⊢
  rw [show eval x (half R) = 1/2 from rfl] at h
  field_simp at h
  linear_combination h / 4 - hv / 2

theorem still_rate (z : Q) (i : I) :
    region.velocity z (still i) (field z i) = 0 := by
  simp only [still,Region.velocity_mul,entry_rate,volume_rate,map_mul,read_v,read_q]
  apply eval_ext
  intro x
  have hv := congrArg (eval x) (g z).volume
  simp only [map_mul,map_pow,map_add,map_one,map_neg,map_zero] at hv ⊢
  rw [show eval x (half R) = 1/2 from rfl]
  linear_combination (eval x (g z).v * (eval x ((g z).q i i))^2 / 2) * hv

private theorem smear (z : Q) (i : I) (a : L) (f : R) :
    (pairAt 1 (ofLabel (region.constant f * a)) (ofLabel (metric.q i i))).val z =
    TorusSpace.avg (f * region.velocity z a (field z i)) := by
  rw [pairAt_eval,momentumAt_label,momentumAt_label]
  change pairing (region.mom z (region.constant f * a)) (field z i) = _
  rw [← region.euler,Region.velocity_mul,Region.velocity_const,Region.read_const,zero_mul,zero_add]

theorem gamma_shifted (z : Q) (i : I) (f : R) :
    (pairAt 1 (ofLabel (region.constant f * shifted i)) (ofLabel (metric.q i i))).val z =
    -3/4 * TorusSpace.avg f := by
  rw [smear,shifted_rate,mul_smul_comm,mul_one,map_smul,smul_eq_mul]

theorem gamma_still (z : Q) (i : I) (f : R) :
    (pairAt 1 (ofLabel (region.constant f * still i)) (ofLabel (metric.q i i))).val z = 0 := by
  rw [smear,still_rate,mul_zero,map_zero]

#print axioms entry_momentum
#print axioms variation
#print axioms read_shifted
#print axioms gamma_shifted
#print axioms gamma_still
end Kinetic
end ADM.MovingGauge.Horizontal
