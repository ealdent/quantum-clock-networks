import GraphSkewExperiment
import GraphCurvatureCost

/-! # The skew graph criterion and four-step return test -/
noncomputable section
namespace ADM.GraphKinematics.Skew
open Filter MeasureTheory Finset
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 850000
set_option maxRecDepth 2400

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {D : Type} [CommRing D] [Algebra ℂ D] [StarRing D]
    {s : Positions D (Lp ℂ 2 μ)} {d : D → Lp ℂ 2 μ}
    {P : Mode.Sector s d} {z a b c e : Ω → ℕ → ℂ}

variable {X C : Type} [TopologicalSpace X] [Fintype C] {W : X → Vec ℂ} {K : ℂ}

open Curvature (step step_limit)
variable [IsProbabilityMeasure μ]
    {H G : s.Operator} {x y : Lp ℂ 2 μ}

structure Pair (s : Positions D (Lp ℂ 2 μ)) (H G : s.Operator) (x y : Lp ℂ 2 μ)
    (C : Type) [Fintype C] (K : ℂ) (W : X → Vec ℂ) where
  left : Tensor D
  right : Tensor D
  A : s.Potential
  B : s.Potential
  d₁ : D → Lp ℂ 2 μ
  d₂ : D → Lp ℂ 2 μ
  first : s.Variation left A x d₁
  second : s.Variation right B y d₂
  same : first.y = second.y
  develops₁ : s.Develops left A H
  develops₂ : s.Develops right B G
  survey : Survey s (d₁-d₂) C K W
  cancel : (∀ p, W p = 0) → ∀ t, d₁ t = d₂ t

namespace Pair
variable (v : Pair s H G x y C K W)
include v

omit [IsProbabilityMeasure μ] in
theorem rule : Rule s (v.d₁ - v.d₂) (channel s H G x y) :=
  variation_rule v.first v.second v.develops₁ v.develops₂ v.same

theorem criterion :
    (∃ z, ∀ p, channel s H G x y p = ⟪z,s.J p⟫_ℂ) ↔ ∀ p, W p = 0 :=
  v.survey.bounded_iff v.rule (fun h t => sub_eq_zero.mpr (v.cancel h t))

theorem detect (ho : ∃ p, W p ≠ 0)
    {U V : ℝ → Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ} (hn : ‖s.J 1‖ = 1)
    (hu : ∀ z, U 0 z = z) (hv : ∀ z, V 0 z = z)
    (hU : ∀ b, HasDerivAt (fun t => (U t).symm (s.J b)) (Complex.I • H (s.insertion b)) 0)
    (hV : ∀ b, HasDerivAt (fun t => (V t).symm (s.J b)) (Complex.I • G (s.insertion b)) 0)
    (hx : HasDerivAt (fun u => V u (s.J 1)) (-Complex.I • x) 0)
    (hy : HasDerivAt (fun t => U t (s.J 1)) (-Complex.I • y) 0) :
    let l := 𝓝[≠] (0:ℝ) ×ˢ 𝓝[≠] (0:ℝ)
    let p := fun t : ℝ × ℝ => miss (s.J 1) (U t.1) (V t.2)
    Tendsto p l (𝓝 0) ∧ Tendsto (fun t => p t / (t.1*t.2)^2) l atTop := by
  have hu' (z) : (U 0).symm z = z := (U 0).injective (by rw [LinearIsometryEquiv.apply_symm_apply,hu])
  have hv' (z) : (V 0).symm z = z := (V 0).injective (by rw [LinearIsometryEquiv.apply_symm_apply,hv])
  exact experiment (A:=fun p : ℝ × ℝ => U p.1) (B:=fun p => V p.2) (t:=Prod.fst)
    (u:=Prod.snd) hn (v.survey.unbounded v.rule ho) tendsto_fst tendsto_snd
    (fun b => (step_limit (U:=fun t => (U t).symm) (hu' _) (hU b)).comp tendsto_fst)
    (fun b => (step_limit (U:=fun t => (V t).symm) (hv' _) (hV b)).comp tendsto_snd)
    ((step_limit (hv _) hx).comp tendsto_snd) ((step_limit (hu _) hy).comp tendsto_fst)

end Pair

#print axioms Pair.rule
#print axioms Pair.criterion
#print axioms Pair.detect

end ADM.GraphKinematics.Skew
