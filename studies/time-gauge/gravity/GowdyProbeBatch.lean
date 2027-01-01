import GowdyProbeEfficient

/-! # Fixed finite design on its own product of Born measures -/
noncomputable section
namespace ADM.Gowdy.Operator.Probe
open MeasureTheory Weyl Physical Renorm Product Filter UV Spectrum
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 2048
open ProbabilityTheory Calibration
open scoped ENNReal


/-- For cutoff n, take 3n frequencies and 3n paired repetitions at each. -/
def box (n : ℕ) : Finset Index := Finset.range (3*n) ×ˢ pairs (3*n)

abbrev Batch (n : ℕ) := (box n) → ℝ

theorem shot_count (n : ℕ) : (box n).card = 18*n^2 := by
  simp [box,pairs,Finset.card_product]
  ring

/-- The numerical estimator uses only the observed finite batch. -/
def inferAreas (n : ℕ) (x : Batch n) :=
  endpoints (fun _ => 3*n) n (pad (box n) x)

@[fun_prop] theorem measurable_estimator (n : ℕ) : Measurable (inferAreas n) :=
  (measurable_endpoints _ _).comp (measurable_pad _)

def addOffset {n : ℕ} (d : ℕ → ℕ → ℝ) (x : Batch n) : Batch n :=
  fun p => x p + d p.val.1 p.val.2.1

theorem registered {n : ℕ} (hn : 0 < n) (d : ℕ → ℕ → ℝ) (x : Batch n) :
    inferAreas n (addOffset d x) = inferAreas n x := by
  unfold inferAreas
  rw [←offset_free (fun _ => 3*n) n d (pad (box n) x)]
  apply finite _ hn
  intro i hi j hj b
  have h : (i,j,b) ∈ box n := by simp [box,pairs,hi,hj]
  simp only [pad,dif_pos h,shifted,addOffset]

theorem batch_value {n : ℕ} (hn : 0 < n) (x : Data) :
    inferAreas n ((box n).restrict x) = endpoints (fun _ => 3*n) n x := by
  apply finite _ hn
  intro i hi j hj b
  have h : (i,j,b) ∈ box n := by simp [box,pairs,hi,hj]
  rw [pad,dif_pos h]
  rfl

variable {s a t : ℝ} (hs : 0 < s) (ha : 0 < a) (ht : 0 < t)

/-- The product postulate for independent preparations is explicit here. -/
def batchLaw (n : ℕ) : Measure (Batch n) :=
  Measure.pi (fun p : box n => law hs ha ht p.val.1 p.val.2.2)

instance batch_probability (n : ℕ) : IsProbabilityMeasure (batchLaw hs ha ht n) := by
  unfold batchLaw
  infer_instance

theorem restriction (n : ℕ) :
    (experiment hs ha ht).map (box n).restrict = batchLaw hs ha ht n :=
  Measure.infinitePi_map_restrict _

theorem batch_event {n : ℕ} (hn : 0 < n) (ε : ℝ) (d : ℕ → ℕ → ℝ) :
    (batchLaw hs ha ht n).real {x | ε < dist (inferAreas n (addOffset d x)) (a,t)} =
    (experiment hs ha ht).real {x | ε < dist (endpoints (fun _ => 3*n) n (shifted d x)) (a,t)} := by
  simp only [registered hn,offset_free]
  have he : MeasurableSet {x : Batch n | ε < dist (inferAreas n x) (a,t)} :=
    measurableSet_lt measurable_const ((measurable_estimator n).dist measurable_const)
  rw [Measure.real,Measure.real,←restriction,Measure.map_apply (Finset.measurable_restrict _) he]
  simp only [Set.preimage_setOf_eq,batch_value hn]

/-- Non-asymptotic endpoint risk, for either orientation and arbitrary common offsets. -/
theorem batch_risk (hne : t ≠ a) {n : ℕ} (hn : 0 < n)
    (hT : 0 < triple harmonicSum n) {u : ℝ} (hu : 0 < u)
    (hc : reciprocalRadius (remainder s a t + u) n ≤ |1/a-1/t|/2) (d : ℕ → ℕ → ℝ) :
    (batchLaw hs ha ht n).real {x | radius a t (remainder s a t + u) n <
      dist (inferAreas n (addOffset d x)) (a,t)} ≤ 6 * pairPower s a t / u^2 := by
  rw [batch_event hs ha ht hn]
  exact efficient_risk hs ha ht hne d hn hT hu hc

/-- Arbitrary accuracy and confidence with the same finite procedure for
every system. The cutoff at which this guarantee holds can depend on the
system, in particular on how close the two positive areas are. -/
theorem batch_accuracy (hne : t ≠ a) {ε δ : ℝ} (he : 0 < ε) (hd : 0 < δ) :
    ∀ᶠ n in atTop, ∀ d : ℕ → ℕ → ℝ,
      (batchLaw hs ha ht n).real {x | ε <
        dist (inferAreas n (addOffset d x)) (a,t)} ≤ δ := by
  let u := Real.sqrt (6 * pairPower s a t / δ) + 1
  have hp : 0 ≤ pairPower s a t := tsum_nonneg (fun _ => sq_nonneg _)
  have hu : 0 < u := by unfold u; positivity
  have hu' : 6 * pairPower s a t / u^2 ≤ δ := by
    rw [div_le_iff₀ (by positivity),mul_comm δ,←div_le_iff₀ hd]
    unfold u
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 6 * pairPower s a t / δ),
      Real.sqrt_nonneg (6 * pairPower s a t / δ)]
  have hc : 0 < |1/a-1/t|/2 := half_pos (abs_pos.mpr (separated hne))
  filter_upwards [eventually_gt_atTop 0,triple_diverges.eventually (eventually_gt_atTop 0),
    (reciprocalRadius_limit (remainder s a t + u)).eventually (gt_mem_nhds hc),
    (radius_limit a t (remainder s a t + u)).eventually (gt_mem_nhds he)]
    with n hn hT hq hR
  intro d
  exact (measureReal_mono (fun _ hx => lt_trans hR hx)).trans
    ((batch_risk hs ha ht hne hn hT hu hq.le d).trans hu')

#print axioms shot_count
#print axioms measurable_estimator
#print axioms registered
#print axioms batch_probability
#print axioms restriction
#print axioms batch_risk
#print axioms batch_accuracy
end ADM.Gowdy.Operator.Probe
