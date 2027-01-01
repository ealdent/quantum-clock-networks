import SplitSemiCriticalTest

/-! # Physical normalization by the same Planck-divided commutator -/
noncomputable section
namespace ADM.Split.Semi
open SplitLimit SplitWick TorusSpace Finset Filter SplitADM Repeat Three
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 950000
set_option maxRecDepth 3000

variable {n : ℕ}

/-- The trace momentum has amplitude d and the commutator divisor is d². -/
def physicalTrace (d : ℝ) : End →ₗ[ℂ] End :=
  ((d^2 : ℝ) : ℂ)⁻¹ • Repeat.act ((d : ℂ) • shiftTrace)

theorem physicalTrace_lie (d : ℝ) (X : End) :
    physicalTrace d X =
      lie (fun _ : Unit => d^2) (fun _ => (d : ℂ) • shiftTrace) (fun _ => X) () := by
  rw [physicalTrace, LinearMap.smul_apply, act_def, smul_smul]
  rfl

theorem physicalTrace_apply (d : ℝ) (hd : d ≠ 0) (X : End) :
    physicalTrace d X = (d : ℂ)⁻¹ • Repeat.act shiftTrace X := by
  have hz := Complex.ofReal_ne_zero.mpr hd
  rw [physicalTrace, LinearMap.smul_apply, Three.act_scalar, smul_smul,
    Complex.ofReal_pow, pow_two, mul_inv, mul_assoc, inv_mul_cancel₀ hz, mul_one]

/-- On the actual scaled fields the trace direction is independent of d. -/
theorem physicalTrace_field (j : ℕ) (d : ℝ) (hd : d ≠ 0) (a : Addr (W.index j) Slot) :
    physicalTrace d ((displaced (Fock (W.index j)) 0 d).φ a) =
      (diagStep (W.index j) a : ℂ) • (1 : End) := by
  rw [physicalTrace_apply d hd, displaced_φ, Pi.zero_apply, Complex.ofReal_zero,
    zero_smul, zero_add, map_smul, inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr hd)]
  exact trace_system j a

theorem physicalTrace_iter (d : ℝ) (hd : d ≠ 0) (k : ℕ) (X : End) :
    (physicalTrace d)^[k] X = (d : ℂ)⁻¹ ^ k • (Repeat.act shiftTrace)^[k] X := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, map_smul, physicalTrace_apply d hd,
      smul_smul, ← pow_succ, Function.iterate_succ_apply']

theorem critical_physical (j : ℕ) (d : ℝ) (hd : d ≠ 0) :
    critical j d =
      vacuum (((22).factorial : ℂ)⁻¹ •
        (physicalTrace d)^[22] (criticalTree j d normalTree)) := by
  rw [critical, part, physicalTrace_iter d hd, smul_comm]
  simp only [map_smul, smul_eq_mul]

#print axioms physicalTrace
#print axioms physicalTrace_lie
#print axioms physicalTrace_apply
#print axioms physicalTrace_field
#print axioms physicalTrace_iter
#print axioms critical_physical

end ADM.Split.Semi
