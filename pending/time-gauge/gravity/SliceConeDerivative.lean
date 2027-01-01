import SliceConePositive
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! # The first variation of a local analytic product law -/
noncomputable section
namespace ADM.Slice.Cone
open Pair Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 290000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1250000

variable {ι E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {P : ι → Op E} {u v w : ℝ → ι → ℝ} {S : Finset ι} {p q k : ι → ℝ}

private theorem analytic_segment (P : ι → Op E)
    (hu : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ i ∈ S, AnalyticAt ℝ (fun s => u s i) t) :
    AnalyticOnNhd ℝ (fun t => weighted S P (u t)) (Set.Icc (0:ℝ) 1) := by
  intro t ht
  unfold weighted
  apply Finset.analyticAt_fun_sum
  intro i hi
  have h : AnalyticAt ℝ (fun s => (u s i : ℂ)) t :=
    (Complex.ofRealCLM.analyticAt _).comp (hu t ht i hi)
  exact h.smul (analyticAt_const (v := P i))

theorem weighted_rate (P : ι → Op E) {t : ℝ}
    (h : ∀ i ∈ S, HasDerivAt (fun s => u s i) (p i) t) :
    HasDerivAt (fun s => weighted S P (u s)) (weighted S P p) t := by
  unfold weighted
  apply HasDerivAt.fun_sum
  intro i hi
  simpa only [Complex.coe_smul] using (h i hi).smul_const (P i)

/-- Only the real scalar functions on the selected outcomes need be analytic.
The identity is continued before taking the right derivative at zero. -/
theorem product_variation
    (hu : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ i ∈ S, AnalyticAt ℝ (fun s => u s i) t)
    (hv : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ i ∈ S, AnalyticAt ℝ (fun s => v s i) t)
    (hw : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ i ∈ S, AnalyticAt ℝ (fun s => w s i) t)
    (hdu : ∀ i ∈ S, HasDerivAt (fun t => u t i) (p i) 0)
    (hdv : ∀ i ∈ S, HasDerivAt (fun t => v t i) (q i) 0)
    (hdw : ∀ i ∈ S, HasDerivAt (fun t => w t i) (k i) 0)
    (h : ∀ᶠ t in 𝓝 (1:ℝ), weighted S P (u t) * weighted S P (v t) = weighted S P (w t)) :
    weighted S P p * weighted S P (v 0) + weighted S P (u 0) * weighted S P q =
      weighted S P k := by
  have h₁ : (1:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  have h₀ : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  have he := ((analytic_segment P hu).mul (analytic_segment P hv)).eqOn_of_preconnected_of_eventuallyEq
    (analytic_segment P hw) isPreconnected_Icc h₁ h
  have hd := (weighted_rate P hdu).fun_mul (weighted_rate P hdv)
  have hg : HasDerivWithinAt (fun t => weighted S P (u t) * weighted S P (v t))
      (weighted S P k) (Set.Icc 0 1) 0 :=
    (weighted_rate P hdw).hasDerivWithinAt.congr (fun _ ht => he ht) (he h₀)
  have hx := uniqueDiffOn_Icc (show (0:ℝ) < 1 from zero_lt_one) 0 h₀
  exact (hd.hasDerivWithinAt.derivWithin hx).symm.trans (hg.derivWithin hx)

theorem derivative
    (hu : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ i ∈ S, AnalyticAt ℝ (fun s => u s i) t)
    (hv : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ i ∈ S, AnalyticAt ℝ (fun s => v s i) t)
    (hw : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ i ∈ S, AnalyticAt ℝ (fun s => w s i) t)
    (hdu : ∀ i ∈ S, HasDerivAt (fun t => u t i) (p i) 0)
    (hdv : ∀ i ∈ S, HasDerivAt (fun t => v t i) 0 0)
    (hdw : ∀ i ∈ S, HasDerivAt (fun t => w t i) (p i ^ 2) 0)
    (h0 : ∀ i ∈ S, v 0 i = p i)
    (h : ∀ᶠ t in 𝓝 (1:ℝ), weighted S P (u t) * weighted S P (v t) = weighted S P (w t)) :
    weighted S P p * weighted S P p = weighted S P (fun i => p i ^ 2) := by
  have he := product_variation (q := fun _ => 0) (k := fun i => p i ^ 2)
    hu hv hw hdu hdv hdw h
  have hv₀ : weighted S P (v 0) = weighted S P p :=
    Finset.sum_congr rfl fun i hi => by rw [h0 i hi]
  have hz : weighted S P (fun _ => 0) = 0 := by simp [weighted]
  rwa [hv₀,hz,mul_zero,add_zero] at he

#print axioms weighted_rate
#print axioms product_variation
#print axioms derivative
end ADM.Slice.Cone
