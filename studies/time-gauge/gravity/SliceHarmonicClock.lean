import SliceHarmonicClockMean
import SliceConfidenceEvent

/-! # From any admissible analytic constant to a form-domain clock bound -/
noncomputable section
namespace ADM.Slice.Confidence.Harmonic
open Filter Set Pair GroupLaw Resolve
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {U : ℝ → Op E} {v : E} {x : ↥(GroupLaw.domain U)} {B c δ ε T a b k C : ℝ}

/-- Applying the analytic input to the constant response rules out
vacuous estimates on empty lag windows. -/
theorem Estimate.lag (he : Estimate a b k) : ∃ t : ℝ, a < |t| ∧ |t| < b := by
  by_contra hn
  have h := he (F := fun _ => 1) (E := 0) (C := 0) le_rfl
    (differentiable_const (1:ℂ)).diffContOnCl (fun _ _ => (norm_one (α := ℂ)).le)
    (fun _ _ => by simp) (fun t ha hb => (hn ⟨t,ha,hb⟩).elim)
  norm_num at h

/-- Even a separate binary test for each pair of candidate times must
respect the same bound, with equal-prior error at most ε on each pair. -/
theorem Estimate.pairs (he : Estimate (2*δ) (T/2) k) (hk : 0 < k)
    (hu : GroupLaw U) (hl : Lower U c) (hv : ‖v‖ = 1) (hb : MeanBound U c v B)
    (h : Event.Pairs U v T δ ε) :
    Real.exp (-(2*k*B)) + (max 0 (1-2*ε))^2 ≤ 1 := by
  have hret : Real.exp (-(k*B)) ≤ Real.sqrt (1-(max 0 (1-2*ε))^2) := by
    apply he.mean hk hu hl hv hb _ (Real.sqrt_nonneg _)
    intro t ha ht
    exact Real.le_sqrt_of_sq_le (le_sub_iff_add_le.mpr (h.overlap hu hv ha ht.le))
  have hpos := Real.sqrt_pos.mp ((Real.exp_pos _).trans_le hret)
  have h' := pow_le_pow_left₀ (Real.exp_pos _).le hret 2
  rw [Real.sq_sqrt hpos.le,sq,← Real.exp_add] at h'
  rw [show -(2*k*B) = -(k*B) + -(k*B) by ring]
  exact le_sub_iff_add_le.mp h'

theorem Estimate.events (he : Estimate (2*δ) (T/2) k) (hk : 0 < k)
    (hu : GroupLaw U) (hl : Lower U c) (hv : ‖v‖ = 1) (hb : MeanBound U c v B)
    {M : Event.Measurement ℝ E} (h : Event.Reads U M v T δ ε) :
    Real.exp (-(2*k*B)) + (max 0 (1-2*ε))^2 ≤ 1 :=
  he.pairs hk hu hl hv hb (h.pairs hu hv)

theorem Estimate.finite (he : Estimate (2*δ) (T/2) k) (hk : 0 < k)
    (hu : GroupLaw U) (hl : Lower U c) (hv : ‖v‖ = 1) (hb : MeanBound U c v B)
    {ι : Type} [Fintype ι] {D : Detector ι E} (h : Confidence.Reads U D v T δ ε) :
    Real.exp (-(2*k*B)) + (max 0 (1-2*ε))^2 ≤ 1 :=
  he.events hk hu hl hv hb ((Event.discrete_reads D).mpr h)

/-- Always report zero. This one-outcome measurement needs no calibration. -/
def constantZero (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] :
    Detector Unit E where
  value _ := 0
  effect _ := 1
  total := by simp
  self _ := star_one _
  positive _ x := by
    rw [ContinuousLinearMap.one_apply,
      show (⟪x,x⟫_ℂ).re = ‖x‖^2 from inner_self_eq_norm_sq (𝕜 := ℂ) x]
    exact sq_nonneg _

/-- The threshold is strict for a closed tolerance interval. At and below
T = 4δ the answer zero is correct on every allowed input, even at zero error. -/
theorem short_exact (hu : GroupLaw U) (hv : ‖v‖ = 1) (hT : T ≤ 4*δ) :
    Confidence.Reads U (constantZero E) v T δ 0 := by
  intro t ht
  have hg : (constantZero E).good δ t = Finset.univ := by
    ext i
    simp only [Detector.mem_good,Finset.mem_univ,iff_true]
    change |(0:ℝ)-t| ≤ δ
    rw [zero_sub,abs_neg]
    linarith only [ht,hT]
  rw [Detector.success,hg,(constantZero E).total,ContinuousLinearMap.one_apply,
    show (⟪U t v,U t v⟫_ℂ).re = ‖U t v‖^2 from inner_self_eq_norm_sq (𝕜 := ℂ) _,
    hu.avg_orbit_norm,hv,one_pow,sub_zero]

#print axioms Estimate.lag
#print axioms Estimate.pairs
#print axioms Estimate.events
#print axioms Estimate.finite
#print axioms short_exact
end ADM.Slice.Confidence.Harmonic
