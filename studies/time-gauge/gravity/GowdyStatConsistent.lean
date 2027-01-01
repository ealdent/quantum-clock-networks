import GowdyStatStream

/-! # Exact recovery as the limit of finite measurements

Use summable failure budgets on growing compact windows. Borel–Cantelli
needs no independence between stages, so each stage can reuse all the
earlier observations. Each preparation still has law bothY s t.
-/
noncomputable section
namespace ADM.Gowdy.UV.Stat
open Real MeasureTheory ProbabilityTheory Set Filter ADM.Quantum.HJ
open scoped Topology NNReal
set_option maxHeartbeats 1150000


variable {s t u : ℝ} {P : Protocol}

private def miss (P : Protocol) (t : ℝ) (n : ℕ) : Set Stream :=
  {ω | t ∈ window n ∧ resolution n ≤ |log t - P.stage n ω|}

private theorem miss_le (h : P.Calibrated s) (t : ℝ) (n : ℕ) :
    (iid s t).real (miss P t n) ≤ (1/2:ℝ)^n := by
  by_cases ht : t ∈ window n
  · have hm : miss P t n =
        first (P.copies n) ⁻¹' (P.test n).failure (P.table n) t (resolution n) := by
      ext ω
      simp [miss,ht,Test.failure,Protocol.stage]
    rw [hm,measureReal_def,← Measure.map_apply (first_measurable _)
      ((P.test n).failure_measurable _ _ _),iid_first]
    exact (h.2 n).2 t ht
  · have hm : miss P t n = ∅ := by ext ω; simp [miss,ht]
    rw [hm,measureReal_empty]
    positivity

theorem Protocol.Calibrated.eventually_accurate (h : P.Calibrated s) (ht : 0 < t) :
    ∀ᵐ ω ∂iid s t, ∀ᶠ n in atTop, |log t - P.stage n ω| < resolution n := by
  have hs : Summable fun n => (iid s t).real (miss P t n) :=
    Summable.of_nonneg_of_le (fun _ => measureReal_nonneg) (miss_le h t)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  have hB : ∑' n, iid s t (miss P t n) ≠ ⊤ := by
    have he (n : ℕ) : ENNReal.ofReal ((iid s t).real (miss P t n)) = iid s t (miss P t n) :=
      ofReal_measureReal (measure_ne_top _ _)
    simpa only [he] using hs.tsum_ofReal_ne_top
  filter_upwards [ae_eventually_notMem hB] with ω hω
  filter_upwards [hω,eventually_window ht] with n hn hw
  exact lt_of_not_ge fun hi => hn ⟨hw,hi⟩

theorem Protocol.Calibrated.consistent (h : P.Calibrated s) (ht : 0 < t) :
    ∀ᵐ ω ∂iid s t, Tendsto (fun n => P.stage n ω) atTop (𝓝 (log t)) := by
  filter_upwards [h.eventually_accurate ht] with ω hω
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hω,tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε)]
    with n hn he
  rw [dist_comm,Real.dist_eq]
  exact hn.trans he

/-- Read the area itself, using the exponential of the limiting log answer. -/
def Protocol.area (P : Protocol) (ω : Stream) : ℝ :=
  exp (limsup (fun n => P.stage n ω) atTop)

theorem Protocol.area_measurable (P : Protocol) : Measurable P.area :=
  continuous_exp.measurable.comp (Measurable.limsup P.stage_measurable)

theorem Protocol.area_invariant (P : Protocol) (θ : ℕ → Tower) (ω : Stream) :
    P.area (fun i => turn (θ i) (ω i)) = P.area ω := by
  simp only [area,stage_invariant]

theorem Protocol.Calibrated.recover (h : P.Calibrated s) (ht : 0 < t) :
    ∀ᵐ ω ∂iid s t, P.area ω = t := by
  filter_upwards [h.consistent ht] with ω hω
  rw [area,hω.limsup_eq,exp_log ht]

theorem recovered_stream (hs : 0 < s) (hinj : Separates s) :
    ∃ read : Stream → ℝ, Measurable read ∧
      (∀ (θ : ℕ → Tower) (ω : Stream), read (fun i => turn (θ i) (ω i)) = read ω) ∧
      ∀ t : ℝ, 0 < t → ∀ᵐ ω ∂iid s t, read ω = t := by
  obtain ⟨P,hP⟩ := protocol hs hinj
  exact ⟨P.area,P.area_measurable,P.area_invariant,fun _ ht => hP.recover ht⟩

theorem stream_singular (hs : 0 < s) (hinj : Separates s) (ht : 0 < t) (hu : 0 < u)
    (hne : t ≠ u) : iid s t ⟂ₘ iid s u := by
  obtain ⟨read,hm,_,hr⟩ := recovered_stream hs hinj
  refine ⟨{ω | read ω = u},measurableSet_eq_fun hm measurable_const,?_,ae_iff.mp (hr u hu)⟩
  refine measure_mono_null ?_ (ae_iff.mp (hr t ht))
  exact fun ω he ht' => hne (ht'.symm.trans he)

#print axioms Protocol.Calibrated.eventually_accurate
#print axioms Protocol.Calibrated.consistent
#print axioms Protocol.area_measurable
#print axioms Protocol.area_invariant
#print axioms Protocol.Calibrated.recover
#print axioms recovered_stream
#print axioms stream_singular
end ADM.Gowdy.UV.Stat
