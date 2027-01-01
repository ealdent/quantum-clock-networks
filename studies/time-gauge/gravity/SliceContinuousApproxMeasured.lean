import SliceContinuousApproxEffect

/-! # Limits of the measured commutator residuals in operator norm -/
noncomputable section
namespace ADM.Slice.ContinuousMeter
open Pair Cone Filter
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1600000

variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {F : Ω → Frame} {z : Jet} {e : V} {l : Cov} {r : Tilt Ω}
open scoped Classical

variable (D : Readout Ω E) (h : ℝ)

namespace Mesh

variable (b : Mesh Ω)

/-- Package the result of one physical test as an operator on probe vectors. -/
def anomaly (T : Accuracy.Test (F ∘ (Subtype.val : ↥b.sites → Ω))) : Op E :=
  (h:ℂ)^2 • Accuracy.action (b.effect D) (Accuracy.raw T)

theorem anomaly_apply (T : Accuracy.Test (F ∘ (Subtype.val : ↥b.sites → Ω)))
    (i₀ : ↥b.sites) (v : E) :
    b.anomaly D h T v = Accuracy.residual T (b.effect D) i₀ h v := by
  rw [Accuracy.residual_eq (b.effect_total D)]
  rfl

omit [CompactSpace Ω] in
def mark (ω₀ : Ω) : ↥b.sites := Classical.choice (b.nonempty ω₀)

end Mesh

namespace Tilt.Realizes

variable (hr : r.Realizes F z e l) (ω₀ : Ω)

/-- The actual three tests in a given mesh. -/
def pulseOp (b : Mesh Ω) (k : Fin 3) : Op E :=
  b.anomaly D h (hr.test Subtype.val (b.mark ω₀) k)

theorem pulseOp_apply (b : Mesh Ω) (k : Fin 3) (v : E) :
    hr.pulseOp D h ω₀ b k v =
      Accuracy.residual (hr.test Subtype.val (b.mark ω₀) k) (b.effect D) (b.mark ω₀) h v :=
  b.anomaly_apply D h _ _ _

def measured (b : Mesh Ω) : Op E :=
  (r.t:ℂ)^2 • (∑ k, (l (TorusSpace.axis k):ℂ) • hr.pulseOp D h ω₀ b k)

theorem measured_eq (b : Mesh Ω) :
    hr.measured D h ω₀ b = (h:ℂ)^2 • b.defect D r.f r.g := by
  ext v
  simp only [measured,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sum_apply,
    pulseOp_apply]
  exact hr.residual Subtype.val (b.effect_total D) (b.mark ω₀) h v

/-- This limit concerns the same finite-sample rule for every symbol.
It only needs continuity of the original scalar directional entry. -/
theorem measured_limit :
    Tendsto (fun j : Mesh.Stage Ω => hr.measured D h ω₀ (Mesh.refineAt j)) atTop
      (𝓝 ((h:ℂ)^2 • D.defect r.f r.g)) := by
  simp_rw [measured_eq]
  exact tendsto_const_nhds.smul (Mesh.defect_limit D r.f r.g)

theorem defect_of_measured_zero (hh : h ≠ 0)
    (hz : Tendsto (fun j : Mesh.Stage Ω => hr.measured D h ω₀ (Mesh.refineAt j))
      atTop (𝓝 0)) : D.defect r.f r.g = 0 :=
  (smul_eq_zero.mp (tendsto_nhds_unique (hr.measured_limit D h ω₀) hz)).resolve_left
    (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hh))

#print axioms pulseOp_apply
#print axioms measured_limit
#print axioms defect_of_measured_zero
end Tilt.Realizes
end ADM.Slice.ContinuousMeter
