import SliceContinuousApproxPulse

/-! # All three physical commutator tests converge simultaneously -/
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

namespace Tilt.Realizes

variable (hr : r.Realizes F z e l) (D : Readout Ω E) (h : ℝ) (ω₀ : Ω)

theorem pulse_eq (b : Mesh Ω) (k : Fin 3)
    (hk : Continuous (fun ξ => Sample.Binary.coord k ((F ξ).up z l))) :
    (r.t:ℂ)^2 • hr.pulseOp D h ω₀ b k =
      (h:ℂ)^2 • b.defect D r.f (r.mixedSymbol F z l (Sample.Binary.coord k) hk) := by
  let a := r.mixedSymbol F z l (Sample.Binary.coord k) hk
  let T := hr.test Subtype.val (b.mark ω₀) k
  have hrow : (r.t ^ 2) • Accuracy.raw T =
        -Accuracy.coeff Finset.univ (fun i : ↥b.sites => r.f i.val) (fun i => a i.val)
          (fun i => (r.f * a) i.val) := by
    funext p
    simp only [Pi.smul_apply,smul_eq_mul,Pi.neg_apply,Accuracy.coeff,
      masked_mem _ (Finset.mem_univ _),neg_sub]
    exact hr.mixed_raw Subtype.val (b.mark ω₀) k hk p.1 p.2
  change (r.t:ℂ)^2 • ((h:ℂ)^2 • Accuracy.action (b.effect D) (Accuracy.raw T)) = _
  rw [smul_comm ((r.t:ℂ)^2) ((h:ℂ)^2)]
  congr 1
  rw [← Complex.ofReal_pow,Complex.coe_smul,
    ← map_smul,hrow,map_neg,Accuracy.action_err (b.effect_total D),Accuracy.err,neg_sub]
  rfl

theorem pulse_limit (k : Fin 3)
    (hk : Continuous (fun ξ => Sample.Binary.coord k ((F ξ).up z l))) :
    Tendsto (fun j : Mesh.Stage Ω => (r.t:ℂ)^2 • hr.pulseOp D h ω₀ (Mesh.refineAt j) k)
      atTop (𝓝 ((h:ℂ)^2 • D.defect r.f
        (r.mixedSymbol F z l (Sample.Binary.coord k) hk))) := by
  simp_rw [hr.pulse_eq D h ω₀ _ k hk]
  exact tendsto_const_nhds.smul (Mesh.defect_limit D _ _)

/-- The pulse triple converges in the product operator norm for every
continuous initial raised direction, on the very same net of finite POVMs. -/
theorem all_pulses (hc : Continuous (fun ξ => (F ξ).up z l)) :
    Tendsto (fun j : Mesh.Stage Ω => fun k : Fin 3 =>
      (r.t:ℂ)^2 • hr.pulseOp D h ω₀ (Mesh.refineAt j) k)
      atTop (𝓝 (fun k => (h:ℂ)^2 • D.defect r.f
        (r.mixedSymbol F z l (Sample.Binary.coord k) ((Sample.Binary.coord k).continuous.comp hc)))) :=
  tendsto_pi_nhds.mpr fun k => hr.pulse_limit D h ω₀ k _

#print axioms pulse_eq
#print axioms pulse_limit
#print axioms all_pulses
end Tilt.Realizes
end ADM.Slice.ContinuousMeter
