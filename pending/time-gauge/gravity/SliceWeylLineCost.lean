import SliceWeylLineCostDetune

/-! # A persistent forbidden line forces a positive tail above every fixed energy -/
noncomputable section
namespace ADM.Slice.Tidal.Fock.Line.Cost
open Filter MeasureTheory WaveSharp
open Quantum.AntiWick.Infinite (neutral)
open scoped Real Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 3000

variable {r : ℚ} {a : ℝ}

/-- The detuning budget depends only on the frequency and the fixed energy cutoff.
The remaining error is bounded by twice the omitted norm. -/
theorem finite_time (hr : ¬∃ m : ℤ, r = 2*(m:ℚ)) {T : ℝ} (hT : 0 < T)
    {A : Pair.Op Space} (hA : ‖A‖ ≤ 1) {v : Space} (hu : ‖v‖ = 1)
    (hv : toAmbient v ∈ neutral) (B : ℝ) :
    ‖coefficient (r:ℝ) A v v T‖ ≤ budget r B / T + 2 * Real.sqrt (1 - Low.weight B v) := by
  let l := low B v
  let w := v - l
  have hres : Real.sqrt (1 - Low.weight B v) = ‖w‖ := by
    have hw : ‖w‖^2 = 1 - Low.weight B v := by rw [residual_sq,hu,one_pow]
    rw [← hw,Real.sqrt_sq (norm_nonneg _)]
  have he : coefficient r A v v T = coefficient r A l l T +
      coefficient r A l w T + coefficient r A w v T := by
    rw [← add_right,show l+w = v by unfold w; abel,← add_left,show l+w = v by unfold w; abel]
  have h1 : ‖coefficient r A l w T‖ ≤ ‖w‖ := by
    refine (bound _ _ _ _ _).trans ?_
    exact mul_le_of_le_one_left (norm_nonneg _) (mul_le_one₀ hA
      (norm_nonneg _) ((low_norm B v).trans hu.le))
  have h2 : ‖coefficient r A w v T‖ ≤ ‖w‖ := by
    refine (bound _ _ _ _ _).trans ?_
    rw [hu,mul_one]
    exact mul_le_of_le_one_left (norm_nonneg _) hA
  rw [he,hres,two_mul,← add_assoc]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add (low_bound hr hT hA hu hv B) h1)) h2)

/-- A common observation-time threshold works for every neutral preparation and
every bounded contraction, without any energy-domain assumption. -/
theorem uniform_escape (hr : ¬∃ m : ℤ, r = 2*(m:ℚ)) (ha : 0 < a) (B : ℝ) :
    ∀ᶠ T : ℝ in atTop, ∀ (v : Space) (A : Pair.Op Space), ‖v‖ = 1 →
      toAmbient v ∈ neutral → ‖A‖ ≤ 1 → a ≤ ‖coefficient r A v v T‖ →
      a^2/16 ≤ 1 - Low.weight B v := by
  have ht : Tendsto (fun T : ℝ => budget r B / T) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  filter_upwards [eventually_gt_atTop (0:ℝ),ht.eventually (gt_mem_nhds (half_pos ha))]
    with T hT hB v A hu hv hA h
  have he := h.trans (finite_time hr hT hA hu hv B)
  have hw : 0 ≤ 1 - Low.weight B v := by
    simpa only [residual_sq,hu,one_pow] using sq_nonneg ‖v-low B v‖
  have hlo : a/4 ≤ Real.sqrt (1 - Low.weight B v) := by
    linarith only [he,show budget r B / T < a/2 from hB]
  have hsq := pow_le_pow_left₀ (by positivity) hlo 2
  rw [Real.sq_sqrt hw] at hsq
  linarith only [hsq]

variable {ι : Type*} {l : Filter ι} {T : ι → ℝ} {A : ι → Pair.Op Space}

theorem escape (hr : ¬∃ m : ℤ, r = 2*(m:ℚ)) (ha : 0 < a)
    (hT : Tendsto T l atTop) {v : ι → Space}
    (hu : ∀ᶠ i in l, ‖v i‖ = 1) (hv : ∀ᶠ i in l, toAmbient (v i) ∈ neutral)
    (hA : ∀ᶠ i in l, ‖A i‖ ≤ 1)
    (h : ∀ᶠ i in l, a ≤ ‖coefficient r (A i) (v i) (v i) (T i)‖) (B : ℝ) :
    ∀ᶠ i in l, a^2/16 ≤ 1 - Low.weight B (v i) := by
  filter_upwards [hT.eventually (uniform_escape hr ha B),hu,hv,hA,h] with i hi h₁ h₂ h₃ h₄
  exact hi (v i) (A i) h₁ h₂ h₃ h₄

theorem energy_diverges (hr : ¬∃ m : ℤ, r = 2*(m:ℚ)) (ha : 0 < a)
    (hT : Tendsto T l atTop) {v : ι → ↥(GroupLaw.domain flow)}
    (hu : ∀ᶠ i in l, ‖(v i).val‖ = 1)
    (hv : ∀ᶠ i in l, toAmbient (v i).val ∈ neutral)
    (hA : ∀ᶠ i in l, ‖A i‖ ≤ 1)
    (h : ∀ᶠ i in l, a ≤ ‖coefficient r (A i) (v i).val (v i).val (T i)‖) :
    Tendsto (fun i => (⟪(v i).val,GroupLaw.energy flow (v i)⟫_ℂ).re) l atTop := by
  apply tendsto_atTop.2
  intro R
  let B := |R| / (a^2/16)
  have hb : 0 ≤ B := by unfold B; positivity
  filter_upwards [escape hr ha hT (v:=fun i => (v i).val) hu hv hA h B,hu] with i hi hu'
  apply le_trans _ (Low.energy_lower (v:=v i) hu' hb)
  refine (le_abs_self R).trans (le_trans ?_ (mul_le_mul_of_nonneg_left hi hb))
  exact le_of_eq (div_mul_cancel₀ |R| (by positivity : a^2/16 ≠ 0)).symm

theorem unit_forbidden : ¬∃ m : ℤ, (1:ℚ) = 2*(m:ℚ) := by
  rintro ⟨m,h⟩
  have h' : (1:ℤ) = 2*m := by exact_mod_cast h
  omega

#print axioms finite_time
#print axioms uniform_escape
#print axioms escape
#print axioms energy_diverges
#print axioms unit_forbidden
end ADM.Slice.Tidal.Fock.Line.Cost
