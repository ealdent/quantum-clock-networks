import SlicePatchDetect

/-! # Recovering pointwise stationarity without a global bound or norm integrability -/
noncomputable section
namespace ADM.Slice
open Filter Set MeasureTheory Pair
open scoped Topology Pointwise
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3300
set_option maxHeartbeats 1200000
open scoped InnerProductSpace
open TopologicalSpace
attribute [local instance] cell_finite
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {U : ℝ → Op E} {F H : X → Op E} {a : X → ℝ} {t r e : ℝ} {A : Set ℝ}
  {G : Pair.Field E} {g : ℝ → X → Block E}

namespace PatchAt

omit [CompleteSpace E] in
/-- Measurable versions of the norm sublevel sets from countably many
vector tests. There is no assumed measurability into the operator norm
topology. All levels are correct off one null set. -/
theorem levels [SeparableSpace E]
    (hv : ∀ v : E, AEStronglyMeasurable (fun x => F x v) cell) :
    ∃ S : ℕ → Set X, (∀ n, MeasurableSet (S n)) ∧
      ∀ᵐ x ∂cell, ∀ n : ℕ, x ∈ S n ↔ ‖F x‖ ≤ n := by
  let d := denseSeq E
  let B (j : ℕ) := (hv (d j)).mk (fun x => F x (d j))
  let S (n : ℕ) := ⋂ j : ℕ, {x | ‖B j x‖ ≤ (n:ℝ) * ‖d j‖}
  have hall : ∀ᵐ x ∂cell, ∀ j, F x (d j) = B j x :=
    ae_all_iff.mpr fun j => (hv (d j)).ae_eq_mk
  refine ⟨S,?_,?_⟩
  · intro n
    exact MeasurableSet.iInter fun j => measurableSet_le
      (hv (d j)).stronglyMeasurable_mk.norm.measurable measurable_const
  filter_upwards [hall] with x hx
  intro n
  simp only [S,mem_iInter,mem_setOf_eq,← hx]
  constructor
  · intro h
    refine (F x).opNorm_le_bound (by positivity) ?_
    exact fun v => (denseRange_denseSeq E).induction_on
      (p:=fun u => ‖F x u‖ ≤ (n:ℝ)*‖u‖) v
      (isClosed_le (F x).continuous.norm (continuous_const.mul continuous_norm)) h
  · exact fun h j => ((F x).le_opNorm (d j)).trans
      (mul_le_mul_of_nonneg_right h (norm_nonneg _))

/-- Vectorwise local stationarity from a countable exhaustion of space
by regions with finite, possibly different bounds. -/
theorem exhausted_test (hu : GroupLaw U) (hm : ¬ Attains U r e)
    (hv : ∀ v : E, AEStronglyMeasurable (fun x => F x v) cell)
    (hs : ∀ᵐ x ∂cell, IsSelfAdjoint (F x))
    (hA : 0 < volume A) (hp : ∀ t ∈ A, PatchAt G g U F t)
    (S : ℕ → Set X) (hS : ∀ n, MeasurableSet (S n))
    (hb : ∀ n : ℕ, ∀ᵐ x ∂cell, x ∈ S n → ‖F x‖ ≤ n)
    (hc : ∀ᵐ x ∂cell, ∃ n, x ∈ S n) (t : ℝ) (v : E) :
    ∀ᵐ x ∂cell, F x (U t v) = U t (F x v) := by
  have ht (n : ℕ) : ∀ᵐ x ∂cell, (S n).indicator F x (U t v) =
      U t ((S n).indicator F x v) := by
    have hD : WeakDensity cell ((S n).indicator F) (fun _ => (n:ℝ)) := by
      apply WeakDensity.bounded
      · intro u
        have he : (fun x => (S n).indicator F x u) = (S n).indicator (fun x => F x u) := by
          funext x
          by_cases hx : x ∈ S n
          · simp only [indicator_of_mem hx]
          simp only [indicator_of_notMem hx,ContinuousLinearMap.zero_apply]
        rw [he]
        exact (hv u).indicator (hS n)
      filter_upwards [hb n] with x hx
      by_cases h : x ∈ S n
      · rw [indicator_of_mem h]
        exact hx h
      rw [indicator_of_notMem h,norm_zero]
      positivity
    refine stationary_test hu hm hD ?_ hA (fun s he => (hp s he).indicator (S n)) t v
    filter_upwards [hs] with x hx
    by_cases h : x ∈ S n
    · rwa [indicator_of_mem h]
    rw [indicator_of_notMem h]
    exact IsSelfAdjoint.zero _
  filter_upwards [hc,ae_all_iff.mpr ht] with x hx hall
  obtain ⟨n,hn⟩ := hx
  simpa only [indicator_of_mem hn] using hall n

/-- A measurable pointwise cap suffices for each fixed test on any
Hilbert space, with no integrability or common upper bound on the cap. -/
theorem capped_test (hu : GroupLaw U) (hm : ¬ Attains U r e)
    (hv : ∀ v : E, AEStronglyMeasurable (fun x => F x v) cell)
    (hs : ∀ᵐ x ∂cell, IsSelfAdjoint (F x))
    (hA : 0 < volume A) (hp : ∀ t ∈ A, PatchAt G g U F t)
    (ha : Measurable a) (hb : ∀ᵐ x ∂cell, ‖F x‖ ≤ a x) (t : ℝ) (v : E) :
    ∀ᵐ x ∂cell, F x (U t v) = U t (F x v) :=
  exhausted_test hu hm hv hs hA hp (fun n => {x | a x ≤ n})
    (fun _ => measurableSet_le ha measurable_const)
    (fun _ => hb.mono fun _ hx h => hx.trans h)
    (Eventually.of_forall fun x => exists_nat_ge (a x)) t v

/-- Matrix element measurability at launch is enough on a separable
Hilbert space. No spatial norm cap or integrability is assumed. -/
theorem stationary [SeparableSpace E] (hu : GroupLaw U) (hm : ¬ Attains U r e)
    (hw : ∀ u v : E, AEStronglyMeasurable (fun x => ⟪u,F x v⟫_ℂ) cell)
    (hs : ∀ᵐ x ∂cell, IsSelfAdjoint (F x))
    (hA : 0 < volume A) (hp : ∀ t ∈ A, PatchAt G g U F t) :
    ∀ᵐ x ∂cell, ∀ t : ℝ, Commute (F x) (U t) := by
  have hv (v : E) : AEStronglyMeasurable (fun x => F x v) cell :=
    WeakDensity.measurable_of_matrix fun u => hw u v
  obtain ⟨S,hS,he⟩ := levels hv
  refine hu.simultaneous (exhausted_test hu hm hv hs hA hp S hS
    (fun n => he.mono fun x hx => (hx n).mp) ?_)
  filter_upwards [he] with x hx
  obtain ⟨n,hn⟩ := exists_nat_ge ‖F x‖
  exact ⟨n,(hx n).mpr hn⟩

#print axioms levels
#print axioms exhausted_test
#print axioms capped_test
#print axioms stationary
end PatchAt
end ADM.Slice
