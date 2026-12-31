import SliceContinuousGeometryRows
import SliceAccuracyProbe

/-! # The ordered defect on a sampled family is an actual commutator test -/
noncomputable section
namespace ADM.Slice.ContinuousMeter
open Pair Cone Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1600000

variable {Ω : Type} [TopologicalSpace Ω]
variable {F : Ω → Frame} {z : Jet} {e : V} {l : Cov} {r : Tilt Ω}
  {π : V →L[ℝ] X} {α : V →L[ℝ] ℝ} {t : ℝ} {f : Frame}

variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {P : ι → Op E}

/-- An arbitrary finite sampling scheme. No injectivity or positivity
is required for the operator identity. -/
def Tilt.finiteDefect (r : Tilt Ω) (σ : ι → Ω) (P : ι → Op E) : Op E :=
  Cone.weighted Finset.univ P (fun i => (r.f*r.g) (σ i)) -
    Cone.weighted Finset.univ P (fun i => r.f (σ i)) *
      Cone.weighted Finset.univ P (fun i => r.g (σ i))

theorem Tilt.Realizes.finite_action (hr : r.Realizes F z e l) (ha : Adapted z e π α)
    (σ : ι → Ω) (ht : ∑ i, P i = 1) :
    (r.t ^ 2) • Accuracy.action P (Accuracy.directed (F:=F ∘ σ)
      (z:=slant z e l r.t) (fun i => hr.admissible (σ i)) l (l.comp π)) =
      r.finiteDefect σ P := by
  have hrow :
      (r.t ^ 2) • Accuracy.directed (F:=F ∘ σ) (z:=slant z e l r.t)
        (fun i => hr.admissible (σ i)) l (l.comp π) =
        -Accuracy.coeff Finset.univ (fun i => r.f (σ i)) (fun i => r.g (σ i))
          (fun i => (r.f * r.g) (σ i)) := by
    funext p
    simp only [Pi.smul_apply,smul_eq_mul,Pi.neg_apply,Accuracy.coeff,
      masked_mem _ (Finset.mem_univ _),neg_sub]
    exact hr.directed ha (σ p.1) (σ p.2)
  rw [← map_smul,hrow,map_neg,Accuracy.action_err ht,Accuracy.err,neg_sub]
  rfl

/-- Centered affine test with outgoing reading adapted to the chosen
base index. The incoming covector will be evaluated by three sine pulses. -/
def Tilt.Realizes.test (hr : r.Realizes F z e l) (σ : ι → Ω) (i₀ : ι)
    (k : Fin 3) : Accuracy.Test (F ∘ σ) :=
  ⟨slant z e l r.t,fun i => hr.admissible (σ i),k,l.comp (pull (F (σ i₀)) z)⟩

theorem Tilt.Realizes.residual (hr : r.Realizes F z e l) (σ : ι → Ω)
    (ht : ∑ i, P i = 1) (i₀ : ι) (h : ℝ) (v : E) :
    (r.t:ℂ)^2 • (∑ k, (l (TorusSpace.axis k):ℂ) •
      Accuracy.residual (hr.test σ i₀ k) P i₀ h v) =
      (h:ℂ)^2 • (r.finiteDefect σ P) v := by
  simp_rw [Accuracy.residual_eq ht]
  rw [← hr.finite_action (hr.adapted (σ i₀)) σ ht,Accuracy.directed_eq]
  simp only [map_sum,map_smul,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
    Complex.coe_smul,← Complex.ofReal_pow,Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_comm (l (TorusSpace.axis k)) (h^2),smul_comm (r.t^2) (h^2)]
  rfl

/-- The three physical pulses suffice for an exact vanishing criterion.
No operator projectivity is assumed. -/
theorem Tilt.Realizes.finiteDefect_zero (hr : r.Realizes F z e l) (σ : ι → Ω)
    (ht : ∑ i, P i = 1) (i₀ : ι) {h : ℝ} (hh : h ≠ 0)
    (hz : ∀ k v, Accuracy.residual (hr.test σ i₀ k) P i₀ h v = 0) :
    r.finiteDefect σ P = 0 := by
  ext v
  have h₀ := hr.residual σ ht i₀ h v
  simp only [hz,smul_zero,Finset.sum_const_zero] at h₀
  exact (smul_eq_zero.mp h₀.symm).resolve_left
    (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hh))

#print axioms Tilt.Realizes.finiteDefect_zero
#print axioms Tilt.Realizes.finite_action
#print axioms Tilt.Realizes.residual
end ADM.Slice.ContinuousMeter
