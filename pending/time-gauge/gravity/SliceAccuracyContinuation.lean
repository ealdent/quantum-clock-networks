import SliceAccuracyFinite
import SliceAccuracyControl
import SliceConeCoefficients

/-! # Continue the finite coefficient subspace instead of continuing measured errors -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Accuracy
open Pair Cone
variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {P : ι → Op E} {i j : ι} {S T : Finset ι} {r a b : ι → ℝ}
  {z : Jet} {F : ι → Frame} {i₀ : ι} {h : ℝ}

/-- Analytic continuation is only applied to exact linear relations between
rows of a finite matrix. We do not analytically continue noisy data. -/
theorem endpoint {B : Submodule ℝ (Row ι)} {f : ℝ → Row ι} {g : Row ι}
    (ha : AnalyticOnNhd ℝ f (Icc 0 1)) (hd : HasDerivAt f g 0)
    (hm : ∀ᶠ s in 𝓝 (1:ℝ), f s ∈ B) : g ∈ B := by
  rw [← Submodule.span_eq B]
  apply span_of_annihilator
  intro L hL
  let A := L.toContinuousLinearMap
  have hc : AnalyticOnNhd ℝ (A ∘ f) (Icc 0 1) :=
    fun t ht => (A.analyticAt _).comp (ha t ht)
  have he : A ∘ f =ᶠ[𝓝 (1:ℝ)] (fun _ => (0:ℝ)) := hm.mono fun _ h => hL _ h
  have h₁ : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  have h₀ : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  have h := hc.eqOn_of_preconnected_of_eventuallyEq
    analyticOnNhd_const isPreconnected_Icc h₁ he
  have hd' := A.hasFDerivAt.comp_hasDerivAt (0:ℝ) hd
  have hg : HasDerivWithinAt (A ∘ f) 0 (Icc 0 1) 0 :=
    (hasDerivAt_const (0:ℝ) (0:ℝ)).hasDerivWithinAt.congr (fun _ ht => h ht) (h h₀)
  have hu := uniqueDiffOn_Icc (show (0:ℝ) < 1 from zero_lt_one) 0 h₀
  exact (hd'.hasDerivWithinAt.derivWithin hu).symm.trans (hg.derivWithin hu)
#print axioms endpoint

end Accuracy

end ADM.Slice
