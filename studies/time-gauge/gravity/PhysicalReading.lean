import OrbitReduction
import ProfilesCoherence
import ProfilesTime

/-!
# A Hilbert space of restrictions of solutions

Quotient by agreement on the rotating family with offsets in [0,1].
Give the offset interval Lebesgue measure. These are choices. The map
below is defined on actual joint solutions and has dense range.
-/
noncomputable section
open RelativeProfiles MeasureTheory Filter Electric.Chart.Integral
namespace TorusSpace.Turning

set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 600000

private theorem plusEq {P : chart.Gen} {e : chart.Triad} {w : ℝ} {p q : Psi}
    (hp : lineEq P e w p) (hq : lineEq P e w q) : lineEq P e w (p+q) := by
  simpa only [lineEq, Pi.add_apply, mul_add] using (HasDerivAt.add hp hq)

private theorem scalarEq (c : ℂ) {P : chart.Gen} {e : chart.Triad} {w : ℝ} {p : Psi}
    (hp : lineEq P e w p) : lineEq P e w (c • p) := by
  unfold lineEq at *
  simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm (-Complex.I * (w:ℂ)) c]
  exact hp.const_mul c

def solutions (k : ℝ) : Submodule ℂ Psi where
  carrier := {p | regularSolution k p}
  zero_mem' := by
    constructor
    · intro e _
      constructor <;> intro v <;> simp [lineEq] <;> exact hasDerivAt_const _ _
    · exact fun _ _ _ _ => differentiableAt_const _
  add_mem' := by
    intro p q hp hq
    refine ⟨fun e h => ⟨fun f => plusEq ((hp.1 e h).1 f) ((hq.1 e h).1 f),
      fun X => plusEq ((hp.1 e h).2 X) ((hq.1 e h).2 X)⟩, ?_⟩
    exact fun a b ha hb => (hp.2 a b ha hb).add (hq.2 a b ha hb)
  smul_mem' := by
    intro c p hp
    refine ⟨fun e h => ⟨fun f => scalarEq c ((hp.1 e h).1 f),
      fun X => scalarEq c ((hp.1 e h).2 X)⟩, ?_⟩
    exact fun a b ha hb => (hp.2 a b ha hb).const_mul c

variable {k : ℝ}

def realize (k : ℝ) : solutions k →ₗ[ℂ] H where
  toFun p := packet (reduced k p.val) (reduced_diff p.property)
  map_add' p q := by
    refine Eq.trans ?_ (MemLp.toLp_add (mem (reduced_diff (p := p.val) p.property))
      (mem (reduced_diff (p := q.val) q.property)))
    apply (packet_eq_iff _ ((reduced_diff (p := p.val) p.property).add
      (reduced_diff (p := q.val) q.property))).mpr
    intro d _
    simp [reduced, strip, mul_add]
  map_smul' c p := by
    refine Eq.trans ?_ (packet_smul c (reduced_diff (p := p.val) p.property))
    apply (packet_eq_iff _ _).mpr
    intro d _
    simp [reduced, strip, mul_left_comm]

def liftProfile (k : ℝ) (q : ℝ → ℂ) (hq : Differentiable ℝ q) : solutions k :=
  ⟨state k q,state_regular k q hq⟩

theorem lifts (k : ℝ) (q : ℝ → ℂ) (hq : Differentiable ℝ q) :
    realize k (liftProfile k q hq) = packet q hq := by
  apply (packet_eq_iff (reduced_diff (state_regular k q hq)) hq).mpr
  intro d _
  exact congrFun (reduced_state k q) d

theorem onto_dense (k : ℝ) : DenseRange (realize k) := by
  refine RelativeProfiles.dense.mono ?_
  rintro y ⟨p,hp,rfl⟩
  exact ⟨_,lifts k p hp⟩

theorem interval_live {d t : ℝ} (hd : d ∈ Set.Icc (0:ℝ) 1) (ht : 0 < t) : live d t :=
  ⟨ht,add_pos_of_pos_of_nonneg ht hd.1⟩

theorem quotient_iff (p q : solutions k) :
    realize k p = realize k q ↔
    ∀ d ∈ Set.Icc (0:ℝ) 1, ∀ t : ℝ, 0 < t → p.val (path d t) = q.val (path d t) := by
  rw [show realize k p = realize k q ↔ _ from
    packet_eq_iff (reduced_diff (p := p.val) p.property) (reduced_diff (p := q.val) q.property)]
  constructor
  · intro he d hd t ht
    have h := interval_live hd ht
    rw [factor p.property h, factor q.property h, he hd]
  · intro h d hd
    have h1 := interval_live hd zero_lt_one
    have he := h d hd 1 zero_lt_one
    rw [factor p.property h1, factor q.property h1] at he
    exact mul_left_cancel₀ (Complex.exp_ne_zero _) he

/-- The proposed projector, evaluated on a genuine joint solution,
uses the actual second clock on the slice where the first reads t.
A common phase has been removed. -/
theorem conditional_amplitudes (p : solutions k) {t : ℝ} (ht : 0 < t) (c : ℝ) :
    ∀ᵐ d ∂ν, left (path d t) = t ∧
    (read t c (realize k p)) d =
      if right (path d t) ≤ c then phase (-k) t * p.val (path d t) else 0 := by
  have ha : ⇑(realize k p) =ᵐ[ν] reduced k p.val := packet_ae _ (reduced_diff p.property)
  have hb : ∀ᵐ d ∂ν, d ∈ Set.Icc (0:ℝ) 1 := ae_restrict_mem measurableSet_Icc
  filter_upwards [read_ae t c (realize k p), ha, hb] with d hr hy hd
  have h := interval_live hd ht
  refine ⟨(readings h).1, ?_⟩
  rw [hr, hy, right, (readings h).2.1, reduced, strip_const p.property (cover d).choose_spec h]
  rfl

theorem one_state (k : ℝ) :
    ∃ p : solutions k, ‖realize k p‖ = 1 ∧
      (∀ t c, probability t c (realize k p) = clip (c-t)) ∧
      ∀ s t, gap (fun c => probability s c (realize k p))
        (fun c => probability t c (realize k p)) = min |s-t| 1 := by
  refine ⟨liftProfile k (fun _ => 1) (differentiable_const _), ?_⟩
  rw [lifts]
  exact ⟨flat_unit,flat_cdf,distance⟩

theorem quantum_test (k : ℝ) :
    ∃ p q : solutions k, ‖realize k p‖ = 1 ∧ ‖realize k q‖ = 1 ∧
      (∀ t c, probability t c (realize k p) = probability t c (realize k q)) ∧
      ‖Relational.project (realize k p) (realize k p)‖ ^ 2 = 1 ∧
      ‖Relational.project (realize k p) (realize k q)‖ ^ 2 = 0 := by
  refine ⟨liftProfile k (fun _ => 1) (differentiable_const _), liftProfile k wave wave_diff, ?_⟩
  rw [lifts, lifts]
  exact ⟨flat_unit,winding_unit,phase_sensitive⟩

#print axioms lifts
#print axioms onto_dense
#print axioms quotient_iff
#print axioms conditional_amplitudes
#print axioms one_state
#print axioms quantum_test
end TorusSpace.Turning
