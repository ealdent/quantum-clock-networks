import YamabeReference
import ShapeOrbit

/-! The nonlocal reference gives a local reading with exact response to
all smooth conformal profiles. -/
noncomputable section
namespace ADM.Quantum.Yamabe
open TorusSpace Wheeler HJ
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
open Half (Positive)
open Filter
open scoped Topology

open ShapeTime (sigma sigma_pos logField log_eval run exp_pos exp_eval log_exp rate drift)

def clock (r : ℝ) (z : Q) : R :=
  r⁻¹ • (logField (sigma z) - logField (reference z))

variable {y z : Q} {r : ℝ}

theorem clock_ratio (r : ℝ) (z : Q) (x : Point) :
    eval x (clock r z) = Real.log (eval x (sigma z) / eval x (reference z)) / r := by
  rw [clock,map_smul,map_sub,smul_eq_mul,log_eval (sigma_pos z),log_eval (reference_pos z),
    Real.log_div (sigma_pos z x).ne' (reference_pos z x).ne',div_eq_inv_mul]

theorem clock_zero {k : ℝ} (hz : UnitMetric z k) (r : ℝ) : clock r z = 0 := by
  rw [clock,reference_eq hz (Related.refl z),sub_self,smul_zero]

theorem clock_stretch (r : ℝ) (z : Q) (x : Point) :
    eval x (clock r z) = (Real.log (eval x (det (g z).q)) -
      Real.log (eval x (det (g (canonical z)).q))) / (4*r) := by
  rw [clock_ratio,reference,← ShapeTime.sigma_fourth,← ShapeTime.sigma_fourth,
    map_pow,map_pow,Real.log_pow,Real.log_pow,
    Real.log_div (sigma_pos z x).ne' (sigma_pos (canonical z) x).ne']
  push_cast
  ring

theorem clock_shape (r : ℝ) (hz : Admits z) {f : R} (hf : Positive f) (hq : (g y).q = f • (g z).q) :
    clock r y = clock r z + (3/(4*r)) • logField f := by
  apply eval_ext
  intro x
  rw [clock_stretch, map_add,clock_stretch,map_smul,smul_eq_mul,log_eval hf,
    (related_scale hf hq).canonical_metric hz,hq,ShapeTime.det_mul,map_mul,map_pow,
    Real.log_mul (pow_ne_zero 3 (hf x).ne')
      (show eval x (det (g z).q) ≠ 0 from ((admissible z).2.2.2 x).ne'),Real.log_pow]
  push_cast
  ring

theorem run_clock (hr : r ≠ 0) (hz : Admits z) (T : R) :
    clock r (run r z T) = clock r z + T := by
  rw [run,clock_shape r hz (exp_pos ((4*r/3) • T)) (ShapeTime.conformal_q z _),log_exp,smul_smul,
    show 3/(4*r)*(4*r/3) = 1 by field_simp,one_smul]

theorem reconstruct (hr : r ≠ 0) (hz : Admits z) :
    (g z).q = ShapeTime.expField ((4*r/3) • clock r z) • (g (canonical z)).q := by
  obtain ⟨hc,k,hu⟩ := canonical_spec hz
  obtain ⟨v,hv,hq⟩ := hc.symm
  rw [clock_shape r hu.admits (pos_pow hv 4) hq,clock_zero hu,zero_add,smul_smul,
    show 4*r/3*(3/(4*r)) = 1 by field_simp,one_smul]
  have e : ShapeTime.expField (logField (v^4)) = v^4 := by
    apply eval_ext
    intro x
    rw [exp_eval,log_eval (pos_pow hv 4),Real.exp_log (pos_pow hv 4 x)]
  rw [e,hq]

theorem unique_metric (hr : r ≠ 0) (hz : Admits z) (h : Related z y) (ht : clock r y = clock r z) :
    (g y).q = (g z).q := by
  rw [reconstruct hr (h.admits hz),h.canonical_metric hz,ht]
  exact (reconstruct hr hz).symm

def transition (r : ℝ) (z : Q) : R :=
  r⁻¹ • (logField (ShapeTime.reference z) - logField (reference z))

theorem overlap (r : ℝ) (h : ShapeTime.Regular z) :
    clock r z = ShapeTime.clock r z + transition r z := by
  apply eval_ext
  intro x
  rw [clock_ratio,map_add,ShapeTime.clock_ratio r h,transition,map_smul,smul_eq_mul,map_sub,
    log_eval (ShapeTime.reference_pos h),log_eval (reference_pos z),
    Real.log_div (sigma_pos z x).ne' (ShapeTime.reference_pos h x).ne',
    Real.log_div (sigma_pos z x).ne' (reference_pos z x).ne']
  ring

theorem transition_fixed (r : ℝ) (hz : Admits z) (h : Related z y) :
    transition r y = transition r z := by
  rw [transition,transition,h.reference_fixed hz]
  obtain ⟨u,hu,hq⟩ := h
  rw [ShapeTime.reference_shape (pos_pow hu 4) hq]

#print axioms clock_shape
#print axioms run_clock
#print axioms reconstruct
#print axioms unique_metric
#print axioms overlap
#print axioms transition_fixed
end ADM.Quantum.Yamabe
