import GowdyStatSamples

/-! # Uniform finite log-area readings from the scaled paired modes

Fix the launch time and a compact positive range of possible observation
times. A variance separation hypothesis yields a finite list of harmonics.
All counts, the rational decision table and the sample size can be fixed
in advance of any measurement.
-/
noncomputable section
namespace ADM.Gowdy.UV.Stat
open Real MeasureTheory ProbabilityTheory Set Filter ADM.Quantum.HJ
open scoped Topology NNReal
set_option maxHeartbeats 1150000

open ADM.Cone.Volume.Read

variable {s t δ ρ : ℝ} {K : Set ℝ} {N : ℕ} {T : Test}

def Test.risk (T : Test) (N : ℕ) : ℝ :=
  (T.modes.card:ℝ)/(4 * (N:ℝ) * (T.tol:ℝ)^2)

theorem Test.risk_le (T : Test) (hr : 0 < ρ) (hN : 0 < N)
    (hn : (T.modes.card:ℝ)/(4 * (T.tol:ℝ)^2 * ρ) ≤ (N:ℝ)) :
    T.risk N ≤ ρ := by
  have hη := T.tol_pos
  have h := (div_le_iff₀ (by positivity : 0 < 4 * (T.tol:ℝ)^2 * ρ)).mp hn
  unfold risk
  apply (div_le_iff₀ (by positivity)).mpr
  exact h.trans_eq (by ring)

theorem Test.sample_size (T : Test) (hr : 0 < ρ) :
    ∃ n : ℕ, 0 < n ∧ ∀ N : ℕ, n ≤ N → T.risk N ≤ ρ := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((T.modes.card:ℝ)/(4 * (T.tol:ℝ)^2 * ρ))
  have hp : 0 < n := by
    have h : (0:ℝ) < n := lt_of_le_of_lt (by positivity) hn
    exact_mod_cast h
  refine ⟨n,hp,fun N hN => T.risk_le hr (hp.trans_le hN) (hn.le.trans ?_)⟩
  exact_mod_cast hN

def Test.answer (T : Test) (D : T.Counts N → ℚ) (ω : Data N) : ℝ := D (T.observe ω)

def Test.failure (T : Test) (D : T.Counts N → ℚ) (t δ : ℝ) : Set (Data N) :=
  {ω | δ ≤ |log t - T.answer D ω|}

theorem Test.answer_measurable (T : Test) (D : T.Counts N → ℚ) : Measurable (T.answer D) :=
  (measurable_of_countable (fun C => (D C:ℝ))).comp (T.observe_measurable N)

theorem Test.answer_invariant (T : Test) (D : T.Counts N → ℚ) (θ : Fin N → Tower) (ω : Data N) :
    T.answer D (fun i => turn (θ i) (ω i)) = T.answer D ω := by
  rw [answer,answer,observe_invariant]

theorem Test.failure_measurable (T : Test) (D : T.Counts N → ℚ) (t δ : ℝ) :
    MeasurableSet (T.failure D t δ) :=
  measurableSet_le measurable_const
    (continuous_abs.measurable.comp (measurable_const.sub (T.answer_measurable D)))

theorem Test.Accurate.union_bound {D : T.Counts N → ℚ} (ha : T.Accurate s K δ D)
    (hK : t ∈ K) {r : ℝ} (hr : ∀ n ∈ T.modes, (draws s t N).real
      {ω | (T.tol:ℝ) < |signal s t n - Trials.average (events n) ω|} ≤ r) :
    (draws s t N).real (T.failure D t δ) ≤ T.modes.card * r := by
  let bad := fun n : ℕ => {ω : Data N |
    (T.tol:ℝ) < |signal s t n - Trials.average (events n) ω|}
  have h : T.failure D t δ ⊆ ⋃ n ∈ T.modes, bad n := by
    intro ω hω
    by_contra hh
    apply not_lt.mpr hω (ha t hK (T.observe ω) ?_)
    intro n
    rw [← T.count_eq]
    exact not_lt.mp fun h' => hh (mem_iUnion₂.mpr ⟨n.val,n.property,h'⟩)
  refine (measureReal_mono h).trans ((measureReal_biUnion_finset_le T.modes bad).trans ?_)
  calc
    _ ≤ ∑ _n ∈ T.modes, r := Finset.sum_le_sum hr
    _ = (T.modes.card:ℝ) * r := by rw [Finset.sum_const,nsmul_eq_mul]

theorem Test.Accurate.failure_bound {D : T.Counts N → ℚ} (ha : T.Accurate s K δ D)
    (hs : 0 < s) (ht : 0 < t) (hK : t ∈ K) (hN : 0 < N) :
    (draws s t N).real (T.failure D t δ) ≤ T.risk N := by
  have h := ha.union_bound hK (fun n _ => (trials hs ht n).error_bound hN T.tol_pos)
  rwa [← mul_div_assoc,mul_one] at h

/-- The same modes and tolerance work for every risk budget, and every
large enough sample size has a rational table valid throughout K. -/
theorem uniform_reading (hs : 0 < s) (hinj : Separates s)
    (hK : IsCompact K) (hk : K ⊆ Ioi 0) (hd : 0 < δ) :
    ∃ T : Test, ∀ ρ : ℝ, 0 < ρ → ∃ m : ℕ, 0 < m ∧ ∀ N : ℕ, m ≤ N →
      ∃ D : T.Counts N → ℚ, ∀ t ∈ K,
        (draws s t N).real (T.failure D t δ) ≤ ρ := by
  obtain ⟨T,hT⟩ := finite_test hs hinj hK hk (half_pos hd)
  refine ⟨T,fun ρ hr => ?_⟩
  obtain ⟨m,hm,hρ⟩ := T.sample_size hr
  refine ⟨m,hm,fun N hN => ?_⟩
  obtain ⟨D,hD⟩ := hT.table hd N
  exact ⟨D,fun t ht => (hD.failure_bound hs (hk ht) ht (hm.trans_le hN)).trans (hρ N hN)⟩

theorem interval_reading (hs : 0 < s) (hinj : Separates s) {a b : ℝ} (ha : 0 < a)
    (hd : 0 < δ) (hr : 0 < ρ) :
    ∃ (T : Test) (N : ℕ) (D : T.Counts N → ℚ), 0 < N ∧
      Measurable (T.answer D) ∧
      (∀ (θ : Fin N → Tower) (ω : Data N),
        T.answer D (fun i => turn (θ i) (ω i)) = T.answer D ω) ∧
      ∀ t ∈ Icc a b, MeasurableSet (T.failure D t δ) ∧
        (draws s t N).real (T.failure D t δ) ≤ ρ := by
  obtain ⟨T,hT⟩ := uniform_reading hs hinj (isCompact_Icc (a := a) (b := b))
    (fun _ hx => ha.trans_le hx.1) hd
  obtain ⟨N,hN,h⟩ := hT ρ hr
  obtain ⟨D,hD⟩ := h N le_rfl
  exact ⟨T,N,D,hN,T.answer_measurable D,T.answer_invariant D,
    fun t ht => ⟨T.failure_measurable D t δ,hD t ht⟩⟩

#print axioms Test.risk_le
#print axioms Test.sample_size
#print axioms Test.answer_measurable
#print axioms Test.answer_invariant
#print axioms Test.failure_measurable
#print axioms Test.Accurate.failure_bound
#print axioms uniform_reading
#print axioms interval_reading
end ADM.Gowdy.UV.Stat
