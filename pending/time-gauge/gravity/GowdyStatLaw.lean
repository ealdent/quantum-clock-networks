import GowdyStatRayleigh
import GowdyUVRadii

/-! # Gauge-invariant one-bit tests for the scaled Gowdy harmonics

Thresholding k times the squared radius at one retains all single-time
variance distinctions. The law under study is the scaled position law.
-/
noncomputable section
namespace ADM.Gowdy.UV.Stat
open Real MeasureTheory ProbabilityTheory Set Filter ADM.Quantum.HJ
open scoped Topology NNReal
set_option maxHeartbeats 1150000


variable {s t r u : ℝ}

abbrev Separates (s : ℝ) : Prop :=
  ∀ t u : ℝ, 0 < t → 0 < u → (∀ n, (scaled (freq n) s t).position =
    (scaled (freq n) s u).position) → t = u

def scaledRadiusLaw (s t : ℝ) := (bothY s t).map radii

def signal (s t : ℝ) (n : ℕ) := exp (-1/(scaled (freq n) s t).position)

def panel (n : ℕ) (a : ℝ) : Set Tower := {r | a < freq n * (r n)^2}

def hit (n : ℕ) : Set Paired := radii ⁻¹' panel n 1

theorem panel_measurable (n : ℕ) (a : ℝ) : MeasurableSet (panel n a) :=
  measurableSet_lt measurable_const (measurable_const.mul ((measurable_pi_apply n).pow_const _))

theorem hit_measurable (n : ℕ) : MeasurableSet (hit n) :=
  measurable_radii (panel_measurable n 1)

theorem hit_invariant (n : ℕ) (θ : Tower) (z : Paired) : turn θ z ∈ hit n ↔ z ∈ hit n := by
  simp only [hit,Set.mem_preimage,radii_invariant]

/-- The implemented test compares a squared radius with the rational 1/(n+1). -/
theorem hit_iff (n : ℕ) (z : Paired) :
    z ∈ hit n ↔ ((1 / ((n : ℚ)+1):ℚ):ℝ) < (radii z n)^2 := by
  change 1 < freq n * (radii z n)^2 ↔ _
  push_cast
  exact (div_lt_iff₀' (freq_pos n)).symm

theorem bothY_probability (s t : ℝ) : IsProbabilityMeasure (bothY s t) := by
  unfold bothY
  infer_instance

private theorem coordinate_law (s t : ℝ) (n : ℕ) :
    (bothY s t).map (Prod.map (fun x : Tower => x n) (fun x : Tower => x n)) =
      (gaussianReal 0 ⟨sigmaY s t n ^ 2,sq_nonneg _⟩).prod
        (gaussianReal 0 ⟨sigmaY s t n ^ 2,sq_nonneg _⟩) := by
  rw [bothY,← Measure.map_prod_map _ _ (measurable_pi_apply n) (measurable_pi_apply n),
    yLaw,Sample.law_eval]

theorem scaled_tail (hs : 0 < s) (ht : 0 < t) (n : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    (scaledRadiusLaw s t).real (panel n a) =
      exp (-a/(scaled (freq n) s t).position) := by
  let v : ℝ≥0 := ⟨sigmaY s t n ^ 2,sq_nonneg _⟩
  have hv : 0 < v := by
    change (0:ℝ) < sigmaY s t n ^ 2
    exact sq_pos_of_pos (sigmaY_pos hs ht n)
  have hk := freq_pos n
  have hp := position_pos hk hs ht
  let e := Prod.map (fun x : Tower => x n) (fun x : Tower => x n)
  have hm : Measurable e := by unfold e; fun_prop
  have he : radii ⁻¹' panel n a = e ⁻¹' exterior (a / freq n) := by
    ext z
    simp only [Set.mem_preimage,panel,Set.mem_setOf_eq,radii,Real.sq_sqrt
      (show 0 ≤ z.1 n ^ 2 + z.2 n ^ 2 by positivity),exterior,e,div_lt_iff₀' hk]
    rfl
  rw [scaledRadiusLaw,measureReal_def,Measure.map_apply measurable_radii
    (panel_measurable n a),he,← Measure.map_apply hm (exterior_measurable _)]
  change ((bothY s t).map e).real (exterior (a/freq n)) = _
  rw [show (bothY s t).map e = (gaussianReal 0 v).prod (gaussianReal 0 v)
    from coordinate_law s t n,rayleigh hv (div_nonneg ha hk.le)]
  change exp (-(a/freq n)/(2*sigmaY s t n ^ 2)) = _
  rw [sigmaY_sq]
  congr 1
  field_simp

theorem hit_probability (hs : 0 < s) (ht : 0 < t) (n : ℕ) :
    (bothY s t).real (hit n) = signal s t n := by
  have h := scaled_tail hs ht n (a := 1) zero_le_one
  rw [scaledRadiusLaw,measureReal_def,Measure.map_apply measurable_radii
    (panel_measurable n 1)] at h
  exact h

theorem signal_eq_iff (n : ℕ) :
    signal s t n = signal r u n ↔
      (scaled (freq n) s t).position = (scaled (freq n) r u).position := by
  simp [signal,Real.exp_injective.eq_iff,neg_div,one_div]

theorem radius_law_iff (hs : 0 < s) (ht : 0 < t) (hr : 0 < r) (hu : 0 < u) :
    scaledRadiusLaw s t = scaledRadiusLaw r u ↔
      ∀ n, (scaled (freq n) s t).position = (scaled (freq n) r u).position := by
  constructor
  · intro h n
    apply (signal_eq_iff n).mp
    rw [signal,signal,← scaled_tail hs ht n zero_le_one,h,scaled_tail hr hu]
    exact zero_le_one
  · intro h
    have he : sigmaY s t = sigmaY r u := by
      funext n
      rw [sigmaY,sigmaY,spread,spread,h n]
    rw [scaledRadiusLaw,scaledRadiusLaw,bothY,bothY,yLaw,yLaw,he]

theorem different_laws (hs : 0 < s) (ht : 0 < t) (hr : 0 < r) (hu : 0 < u)
    (n : ℕ) (h : (scaled (freq n) s t).position ≠ (scaled (freq n) r u).position) :
    scaledRadiusLaw s t ≠ scaledRadiusLaw r u :=
  fun e => h ((radius_law_iff hs ht hr hu).mp e n)

theorem identified (hs : 0 < s) (hinj : Separates s) (ht : 0 < t) (hu : 0 < u) :
    scaledRadiusLaw s t = scaledRadiusLaw s u ↔ t = u :=
  ⟨fun h => hinj _ _ ht hu ((radius_law_iff hs ht hs hu).mp h),congrArg _⟩

theorem signal_continuous (hs : 0 < s) (n : ℕ) :
    Continuous (fun l : ℝ => signal s (exp l) n) := by
  apply continuous_iff_continuousAt.mpr
  intro l
  have ht := exp_pos l
  have hc : ContinuousAt (fun t => (scaled (freq n) s t).position) (exp l) :=
    ((y_deriv (launch (freq n) s 1 0) ht).continuousAt.pow 2).add
      ((y_deriv (launch (freq n) s 0 1) ht).continuousAt.pow 2)
  have hp := (position_pos (freq_pos n) hs ht).ne'
  have he : ContinuousAt (fun k => (scaled (freq n) s (exp k)).position) l :=
    hc.comp (continuous_exp.continuousAt (x := l))
  have hh : ContinuousAt (fun _ : ℝ => (-1 : ℝ)) l := continuousAt_const
  exact continuous_exp.continuousAt.comp (hh.div he hp)

#print axioms hit_invariant
#print axioms hit_iff
#print axioms scaled_tail
#print axioms hit_probability
#print axioms radius_law_iff
#print axioms different_laws
#print axioms identified
#print axioms signal_continuous
end ADM.Gowdy.UV.Stat
