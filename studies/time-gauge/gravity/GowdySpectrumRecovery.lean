import GowdySpectrumFive

/-!
# Joint spectral endpoint reconstruction

Read the chosen spectral edges for the five pairs of harmonics
(k,2k), (k,3k), (k,4k), (2k,3k), (3k,4k). All five streams may carry
an unknown common offset and errors vanishing at infinity. Neither
the offset nor a starting area is supplied to the estimator.
-/
noncomputable section
namespace ADM.Gowdy.Operator.Spectrum
open MeasureTheory Weyl Physical Renorm Product Filter UV
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 2048


namespace Charges
open Calibration

abbrev Readings := ℕ → ℕ → ℝ

/-- Agreement on the five spectral edges up to a common limiting offset. -/
def Accurate (T : Observable) (g : Readings) : Prop :=
  ∃ c : ℝ, let L := fun (p q : ℕ → ℕ) =>
    Tendsto (fun i => g (p i) (q i) - observed T (p i) (q i)) atTop (𝓝 c)
  let j := fun i => multiple i 1
  let l := fun i => multiple i 2
  let m := fun i => multiple i 3
  L id j ∧ L id l ∧ L id m ∧ L j l ∧ L l m

theorem common_offset (T : Observable) (c : ℝ) :
    Accurate T (fun i j => observed T i j + c) := by
  refine ⟨c,?_⟩
  simp only [add_sub_cancel_left]
  exact ⟨tendsto_const_nhds,tendsto_const_nhds,tendsto_const_nhds,tendsto_const_nhds,
    tendsto_const_nhds⟩

theorem exact_data (T : Observable) : Accurate T (observed T) := by
  simpa only [add_zero] using common_offset T 0

theorem Accurate.five_limit {T : Observable} {g : Readings} (h : Accurate T g) :
    Tendsto (fun i => five g i - five (observed T) i) atTop (𝓝 0) := by
  obtain ⟨c,h₁,h₂,h₃,h₄,h₅⟩ := h
  have e := ((((h₁.const_mul (-9)).add (h₂.const_mul 2)).add
    (h₃.const_mul 6)).add (h₄.const_mul 3)).sub (h₅.const_mul 2)
  rw [show -9*c+2*c+6*c+3*c-2*c = 0 by ring] at e
  refine e.congr' (Eventually.of_forall fun i => ?_)
  dsimp only [five,id]
  ring

theorem Accurate.scan_limit {T : Observable} {g : Readings} (h : Accurate T g) :
    Tendsto (fun i => freq i * (scan g i - scan (observed T) i)) atTop (𝓝 0) := by
  have he := h.five_limit.const_mul (Back.period/24)
  rw [mul_zero] at he
  refine he.congr' (Eventually.of_forall fun i => ?_)
  simp only [scan,←sub_div,mul_div_cancel₀ _ (freq_pos i).ne',mul_sub]

def inferAreas (g : Readings) (n : ℕ) := estimate (scan g) n

variable {s a t r b u : ℝ}

theorem recovers (hs : 0 < s) (ha : 0 < a) (ht : 0 < t) (hne : t ≠ a)
    {g : Readings} (h : Accurate (accumulated hs ha ht).metricMean g) :
    Tendsto (inferAreas g) atTop (𝓝 (a,t)) := by
  have he := h.scan_limit
  rw [scan_exact] at he
  exact stable_limit (lines_fit hs ha ht) ha ht hne he

theorem ideal (hs : 0 < s) (ha : 0 < a) (ht : 0 < t) (hne : t ≠ a) :
    Tendsto (inferAreas (observed (accumulated hs ha ht).metricMean)) atTop (𝓝 (a,t)) :=
  recovers hs ha ht hne (exact_data _)

theorem identifiability (hs : 0 < s) (ha : 0 < a) (ht : 0 < t)
    (hr : 0 < r) (hb : 0 < b) (hu : 0 < u)
    (hne : t ≠ a) (hne' : u ≠ b) (g : Readings)
    (h : Accurate (accumulated hs ha ht).metricMean g)
    (h' : Accurate (accumulated hr hb hu).metricMean g) : a = b ∧ t = u :=
  Prod.mk.inj (tendsto_nhds_unique (recovers hs ha ht hne h) (recovers hr hb hu hne' h'))

#print axioms common_offset
#print axioms Accurate.scan_limit
#print axioms recovers
#print axioms ideal
#print axioms identifiability
end Charges
end ADM.Gowdy.Operator.Spectrum
