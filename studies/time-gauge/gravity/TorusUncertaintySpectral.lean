import Mathlib.MeasureTheory.Measure.CharacteristicFunction
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Linarith

/-! # A spectral Weyl pair and interval translations

Only the PVM axioms, the two characteristic functions and the Weyl relation
are used. No joint law for position and momentum is assumed. -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Uncertainty
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace Real ENNReal
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 200000

/-- A real sharp observable, expressed through its vector measures and cuts. -/
structure Spectral (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  law : H → Measure ℝ
  finite : ∀ ψ, IsFiniteMeasure (law ψ)
  cut : Set ℝ → H →L[ℂ] H
  whole : ∀ ψ, cut univ ψ = ψ
  mass : ∀ S, MeasurableSet S → ∀ ψ, (law ψ).real S = ‖cut S ψ‖^2
  adj : ∀ S, MeasurableSet S → ∀ ψ v, ⟪cut S ψ,v⟫_ℂ = ⟪ψ,cut S v⟫_ℂ
  meet : ∀ S T, MeasurableSet S → MeasurableSet T → ∀ ψ, cut S (cut T ψ) = cut (S ∩ T) ψ

attribute [instance] Spectral.finite

/-- Exponentials V(t)=exp(itq), U(r)=exp(ir p). The signed scale h is ℏ. -/
structure Weyl (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] (h : ℝ) where
  q : Spectral H
  p : Spectral H
  V : ℝ → H ≃ₗᵢ[ℂ] H
  U : ℝ → H ≃ₗᵢ[ℂ] H
  modulation : ∀ t ψ, ⟪ψ,V t ψ⟫_ℂ = charFun (q.law ψ) t
  translation : ∀ r ψ, ⟪ψ,U r ψ⟫_ℂ = charFun (p.law ψ) r
  commute : ∀ t r ψ, V t (U r ψ) =
    Complex.exp ((((-h*r)*t:ℝ):ℂ) * Complex.I) • U r (V t ψ)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

namespace Spectral
variable (A : Spectral H) {S : Set ℝ}

theorem total (ψ : H) : (A.law ψ).real univ = ‖ψ‖^2 := by
  rw [A.mass _ MeasurableSet.univ,A.whole]

theorem repro (hS : MeasurableSet S) (ψ : H) : A.cut S (A.cut S ψ) = A.cut S ψ := by
  rw [A.meet _ _ hS hS,inter_self]

theorem test (hS : MeasurableSet S) (ψ : H) : (⟪ψ,A.cut S ψ⟫_ℂ).re = ‖A.cut S ψ‖^2 := by
  have e := A.adj S hS ψ (A.cut S ψ)
  rw [A.repro hS] at e
  rw [← e]
  exact inner_self_eq_norm_sq (𝕜:=ℂ) _

theorem cut_zero (hS : MeasurableSet S) {ψ : H} (he : A.law ψ S = 0) :
    A.cut S ψ = 0 := by
  have e := A.mass S hS ψ
  rw [Measure.real,he,ENNReal.toReal_zero] at e
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp e.symm)

theorem supported (hS : MeasurableSet S) (ψ : H) : A.law (A.cut S ψ) Sᶜ = 0 := by
  have e := A.mass Sᶜ hS.compl (A.cut S ψ)
  rw [A.meet _ _ hS.compl hS,compl_inter_self,A.cut_zero MeasurableSet.empty
    (measure_empty (μ:= A.law ψ)),norm_zero,sq,zero_mul] at e
  exact (ENNReal.toReal_eq_zero_iff _).mp e |>.resolve_right (measure_ne_top _ _)

end Spectral
variable {h : ℝ} (W : Weyl H h)

theorem Weyl.shift (ψ : H) (r : ℝ) :
    W.q.law (W.U r ψ) = (W.q.law ψ).map (· + (-h*r)) := by
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_map_add_const,← W.modulation,← W.modulation,W.commute,inner_smul_right,
    LinearIsometryEquiv.inner_map_map]
  rw [show ⟪-h*r,t⟫_ℝ = (-h*r)*t by simp [mul_comm],mul_comm]

theorem Weyl.disjoint {S : Set ℝ} (hS : MeasurableSet S) (ψ : H) (r : ℝ)
    (hd : ∀ x ∈ S, x + (-h*r) ∉ S) :
    charFun (W.p.law (W.q.cut S ψ)) r = 0 := by
  have hm : W.q.law (W.U r (W.q.cut S ψ)) S = 0 := by
    rw [W.shift,Measure.map_apply (by fun_prop) hS]
    exact measure_mono_null (fun x hx hy => hd x hy hx) (W.q.supported hS ψ)
  rw [← W.translation,W.q.adj S hS,W.q.cut_zero hS hm,inner_zero_right]

#print axioms Spectral.supported
#print axioms Weyl.shift
#print axioms Weyl.disjoint
end ADM.Quantum.TorusAtlas.Uncertainty
