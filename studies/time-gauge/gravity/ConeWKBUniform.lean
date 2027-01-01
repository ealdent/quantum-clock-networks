import ConeWKBHilbert

/-! # Uniform convergence of the exact wave after removing the carrier phase -/
noncomputable section
namespace ADM.Cone.Volume.WKB
open KG.Observe Set MeasureTheory Filter
open scoped Topology
set_option maxHeartbeats 1000000

variable {c k T : ℝ} {f : Field} {J K : ℝ → ℝ}

namespace Envelope

variable (h : Envelope c k T f) (b : Bounds T f J K)
  (hi : MemLp (start f) 2 (volume : Measure ℝ)) (hc : c ≠ 0)

def envelope_state (V : Icc (1:ℝ) T) : H :=
  (h.envelope_mem b hi V.property).toLp (fun x => f (V.val,x))

def exact_state (M : Ioi (0:ℝ)) (V : Icc (1:ℝ) T) : H :=
  (h.exact_mem b hi M.property hc V.property).toLp (fun x => exactWave M c k f (V.val,x))

def corrected (M : Ioi (0:ℝ)) (V : Icc (1:ℝ) T) : H :=
  (phase M c V)⁻¹ • h.exact_state b hi hc M V

theorem state_bound (M : Ioi (0:ℝ)) (V : Icc (1:ℝ) T) :
    ‖h.exact_state b hi hc M V - phase M c V • h.envelope_state b hi V‖ ≤
      constant c T J K / (M:ℝ) :=
  h.L2_bound b M.property hc V.property

theorem corrected_bound (M : Ioi (0:ℝ)) (V : Icc (1:ℝ) T) :
    dist (h.envelope_state b hi V) (h.corrected b hi hc M V) ≤
      constant c T J K / (M:ℝ) := by
  have hp : phase M c V ≠ 0 := Complex.exp_ne_zero _
  rw [dist_comm, dist_eq_norm, corrected, ← inv_smul_smul₀ hp (h.envelope_state b hi V),
    ← smul_sub, norm_smul, norm_inv, phase_norm, inv_one, one_mul]
  exact h.state_bound b hi hc M V

theorem uniform :
    TendstoUniformly (h.corrected b hi hc) (h.envelope_state b hi) atTop := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε he
  let C := constant c T J K
  let m₀ : Ioi (0:ℝ) := ⟨max (C / ε) 0 + 1, by
    change 0 < max (C / ε) 0 + 1
    linarith [le_max_right (C/ε) 0]⟩
  filter_upwards [eventually_ge_atTop m₀] with M hM
  intro V
  refine (h.corrected_bound b hi hc M V).trans_lt ?_
  have hm : 0 < (M:ℝ) := M.property
  have hs : C/ε < (M:ℝ) :=
    lt_of_lt_of_le (show C/ε < (m₀:ℝ) by
      change C/ε < max (C/ε) 0 + 1
      linarith [le_max_left (C/ε) 0]) hM
  exact (div_lt_iff₀ hm).mpr ((div_lt_iff₀' he).mp hs)

#print axioms state_bound
#print axioms corrected_bound
#print axioms uniform
end Envelope
end ADM.Cone.Volume.WKB
