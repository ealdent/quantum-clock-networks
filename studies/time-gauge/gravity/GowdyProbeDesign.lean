import GowdyProbeTwoRisk

/-! # Three preparations and a finite design uniform on a prescribed window -/
noncomputable section
namespace ADM.Gowdy.Operator.Probe
open MeasureTheory Weyl Physical Renorm Product Filter UV Spectrum
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 2048
open ProbabilityTheory Calibration
open scoped ENNReal

namespace TwoMode


/-- Frequencies k = i+1 and 2k, with a separate vacuum control for
each repetition at each frequency. -/
def design (i : ℕ) := ({i,partner i} : Finset ℕ) ×ˢ pairs (repeats i)

abbrev Record (i : ℕ) := (design i) → ℝ

theorem count (i : ℕ) : (design i).card = 4 * (i+1)^4 := by
  have h : i ≠ partner i := by unfold partner; omega
  simp [design,pairs,Finset.card_product,h,repeats]
  ring

def report (i : ℕ) (x : Record i) := read i (pad (design i) x)

def register {i : ℕ} (d : ℕ → ℕ → ℝ) (x : Record i) : Record i :=
  fun p => x p + d p.val.1 p.val.2.1

@[fun_prop] theorem measurable_report (i : ℕ) : Measurable (report i) :=
  (measurable_read _).comp (measurable_pad _)

theorem used {i : ℕ} {x y : Data} (h : ∀ p ∈ design i, x p = y p) :
    read i x = read i y := by
  have e (j : ℕ) (hj : j ∈ ({i,partner i} : Finset ℕ)) :
      contrast j (repeats i) x = contrast j (repeats i) y := by
    apply finite_contrast
    intro k hk b
    exact h _ (Finset.mem_product.mpr ⟨hj,by simp [pairs,hk]⟩)
  rw [read,read,e i (by simp),e (partner i) (by simp)]

theorem invariant {i : ℕ} (d : ℕ → ℕ → ℝ) (x : Record i) :
    report i (register d x) = report i x := by
  unfold report
  rw [←read_shifted i d (pad (design i) x)]
  apply used
  intro p hp
  simp only [pad,dif_pos hp,register,shifted]

theorem report_eq (i : ℕ) (x : Data) : report i ((design i).restrict x) = read i x := by
  apply used
  intro p hp
  rw [pad,dif_pos hp]
  rfl

variable {r M g s a t u ε δ : ℝ} {i : ℕ}

/-- The outcome distribution on the finite set of requested shots. -/
def distribution (hs : 0 < s) (ha : 0 < a) (ht : 0 < t) (i : ℕ) : Measure (Record i) :=
  Measure.pi (fun p : design i => law hs ha ht p.val.1 p.val.2.2)

instance probability_record (hs : 0 < s) (ha : 0 < a) (ht : 0 < t) (i : ℕ) :
    IsProbabilityMeasure (distribution hs ha ht i) := by
  unfold distribution
  infer_instance

theorem finite_law (hs : 0 < s) (ha : 0 < a) (ht : 0 < t) (i : ℕ) :
    (experiment hs ha ht).map (design i).restrict = distribution hs ha ht i :=
  Measure.infinitePi_map_restrict _

/-- A priori risk bound. No endpoint appears in the confidence radius
or on the right-hand side. -/
theorem finite_risk (w : Window r M g s a t) (hu : 0 < u)
    (hc : Q (bias r M + u) (freq i) ≤ floorGap M g/2) (d : ℕ → ℕ → ℝ) :
    (distribution w.hs w.ha w.ht i).real {x | confidence r M g u (freq i) <
      dist (report i (register d x)) (a,t)} ≤ 6 * pairBound r M ^ 2 / u^2 := by
  simp only [invariant]
  have he : MeasurableSet {x : Record i | confidence r M g u (freq i) <
      dist (report i x) (a,t)} :=
    measurableSet_lt measurable_const ((measurable_report i).dist measurable_const)
  rw [Measure.real,←finite_law,Measure.map_apply (Finset.measurable_restrict _) he]
  simp only [Set.preimage_setOf_eq,report_eq]
  exact w.risk (fresh w.hs w.ha w.ht) hu hc

def allowance (r M δ : ℝ) := Real.sqrt (6 * pairBound r M ^ 2 / δ) + 1

/-- Two explicit inequalities involving just the declared bounds, accuracy,
risk and frequency. No unknown time or measured outcome is an input. -/
def Adequate (r M g ε δ : ℝ) (i : ℕ) : Prop :=
  Q (bias r M + allowance r M δ) (freq i) ≤ floorGap M g/2 ∧
    confidence r M g (allowance r M δ) (freq i) ≤ ε

theorem enough (hM : 0 < M) (hg : 0 < g) (he : 0 < ε) :
    ∀ᶠ i in atTop, Adequate r M g ε δ i := by
  have hp : 0 < floorGap M g/2 := half_pos (div_pos hg (pow_pos hM _))
  filter_upwards [(Q_limit (bias r M + allowance r M δ)).eventually (gt_mem_nhds hp),
    (confidence_limit r M g (allowance r M δ)).eventually (gt_mem_nhds he)]
    with i hq hr
  exact ⟨hq.le,hr.le⟩

theorem certified (hd : 0 < δ) (hi : Adequate r M g ε δ i)
    (w : Window r M g s a t) (d : ℕ → ℕ → ℝ) :
    (distribution w.hs w.ha w.ht i).real {x | ε <
      dist (report i (register d x)) (a,t)} ≤ δ := by
  have hu : 0 < allowance r M δ := by unfold allowance; positivity
  refine (measureReal_mono (fun _ hx => lt_of_le_of_lt hi.2 hx)).trans
    ((finite_risk w hu hi.1 d).trans ?_)
  rw [div_le_iff₀ (by positivity),mul_comm δ,←div_le_iff₀ hd]
  unfold allowance
  nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 6 * pairBound r M ^ 2 / δ),
    Real.sqrt_nonneg (6 * pairBound r M ^ 2 / δ)]

/-- A single cutoff suffices simultaneously for all allowed references,
unknown endpoints in either order, and paired offsets. -/
theorem uniform_accuracy (hM : 0 < M) (hg : 0 < g) (he : 0 < ε) (hd : 0 < δ) :
    ∀ᶠ i in atTop, ∀ ⦃s a t⦄ (w : Window r M g s a t) (d : ℕ → ℕ → ℝ),
      (distribution w.hs w.ha w.ht i).real {x | ε <
        dist (report i (register d x)) (a,t)} ≤ δ := by
  filter_upwards [enough (r := r) (δ := δ) hM hg he] with i hi
  exact fun _ _ _ w d => certified hd hi w d

#print axioms count
#print axioms measurable_report
#print axioms invariant
#print axioms finite_law
#print axioms finite_risk
#print axioms enough
#print axioms certified
#print axioms uniform_accuracy
end TwoMode
end ADM.Gowdy.Operator.Probe
