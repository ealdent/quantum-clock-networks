import Frontiers.path_capacity.extensions.RemoteInverse

/-! Exact postselection test. A failure flag is allowed and charged. Every accepted event must have the intended matrix times the same global success probability. -/
namespace RemoteTime
open PathClock PathMoments Matrix Finset SignalInfo MeasureTheory Real
open scoped MatrixOrder ComplexOrder
noncomputable section
variable {d : ℕ} {J : Type} [Fintype J] [DecidableEq J]

/-- A success sub-POVM with a single failure effect 1 − E(whole window). -/
structure FilterReader (J : Type) [Fintype J] [DecidableEq J] where
  E : Set Interval → CMat J
  pos : ∀ s, MeasurableSet s → (E s).PosSemidef
  fail : (1 - E Set.univ).PosSemidef
  sigma : ∀ B : ℕ → Set Interval, (∀ n, MeasurableSet (B n)) →
    (Pairwise fun i j => Disjoint (B i) (B j)) →
    ∀ a b, HasSum (fun n => E (B n) a b) (E (⋃ n, B n) a b)

def selects {C : Clock d} (R : Joint C J) (D : FilterReader J) (μ : Measure Interval) (q : ℝ) :=
  ∀ s, MeasurableSet s → read R.state (D.E s) = q • event C μ s

/-- Keep the target marginal fixed to the dephased initial state.
The initial correlations and the reader are both free to vary. -/
def possibleAt (C : Clock d) (μ : Measure Interval) (q : ℝ) : Prop :=
  0 ≤ q ∧ ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (R : Joint C J)
    (D : FilterReader J), read R.state 1 = marginalState C ∧ selects R D μ q

variable {C : Clock d} {μ : Measure Interval} {q : ℝ}

theorem residual (h : possibleAt C μ q) :
    (marginalState C - q • C.source.average μ).PosSemidef := by
  obtain ⟨_,T,e,f,R,D,t,z⟩ := h
  have a := z Set.univ MeasurableSet.univ
  rw [event_all] at a
  have m := positive_read R.state R.pos D.fail
  rwa [read_sub,t,a] at m

theorem success [IsProbabilityMeasure μ] {R : Joint C J} {D : FilterReader J}
    (h : selects R D μ q) :
    (read R.state (D.E Set.univ)).trace = (q:ℂ) ∧
    (read R.state (1-D.E Set.univ)).trace = 1 - (q:ℂ) := by
  have u : (read R.state 1).trace = 1 := by
    simp only [trace,diag_apply,read_total]
    simpa only [trace,diag_apply,Fintype.sum_prod_type] using R.tr
  have a : (read R.state (D.E Set.univ)).trace = (q:ℂ) := by
    rw [h _ MeasurableSet.univ,Matrix.trace_smul,event_trace]
    simp [Complex.real_smul]
  exact ⟨a,by rw [read_sub,Matrix.trace_sub,u,a]⟩

def fits (C : Clock d) (μ : Measure Interval) (q : ℝ) : Prop :=
  (1 - q • screen C μ Set.univ).PosSemidef

theorem fits_iff : fits C μ q ↔ (marginalState C - q • C.source.average μ).PosSemidef := by
  rw [fits,← reflects,read_sub,read_scale,fixed,resolve,event_all]

def accept [IsProbabilityMeasure μ] (p : 0 ≤ q) (k : fits C μ q) : FilterReader C.active where
  E s := q • screen C μ s
  pos s _ := (positive C μ s).smul p
  fail := k
  sigma B m h a b := by
    simp only [Matrix.smul_apply]
    exact (additive μ _ (continuous C) B m h a b).const_smul q

theorem selected [IsProbabilityMeasure μ] (p : 0 ≤ q) (k : fits C μ q) :
    selects (source C) (accept p k) μ q := by
  intro s _
  change read (pair C) (q • screen C μ s) = _
  rw [read_scale,resolve]

theorem filter_iff [IsProbabilityMeasure μ] : possibleAt C μ q ↔ 0 ≤ q ∧ fits C μ q :=
  ⟨fun t => ⟨t.1,fits_iff.mpr (residual t)⟩,fun ⟨p,k⟩ =>
    ⟨p,C.active,inferInstance,inferInstance,source C,accept p k,fixed C,selected p k⟩⟩

end
end RemoteTime
