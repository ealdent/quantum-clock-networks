import SliceConfidenceEventMap

/-! # Universal confidence limits for arbitrary event measurements -/
noncomputable section
namespace ADM.Slice.Confidence.Event
open Filter Set Pair GroupLaw Resolve
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {U : ℝ → Op E} {v x y : E} {B c δ ε T a C s t : ℝ}

variable (M : Measurement ℝ E)

/-- A clock with real outcomes, whether discrete or continuous, obeys
the binary error bound derived from its energy budget. -/
theorem tradeoff (hu : GroupLaw U) (hl : Lower U c)
    (hv : ‖v‖ = 1) (hb : MeanBound U c v B)
    (hd : 0 < δ) (he : 0 ≤ ε) (hT : 144*δ ≤ T) (h : Reads U M v T δ ε) :
    Real.exp (-56*δ*B) + (max 0 (1-2*ε))^2 ≤ 1 :=
  (h.pairs hu hv).tradeoff hu hl hv hb hd he hT

theorem binary_floor (hu : GroupLaw U) (hl : Lower U c)
    (hv : ‖v‖ = 1) (hb : MeanBound U c v B)
    (hd : 0 < δ) (he : 0 ≤ ε) (hT : 144*δ ≤ T) (h : Reads U M v T δ ε) :
    (1 - Real.sqrt (1 - Real.exp (-56*δ*B))) / 2 ≤ ε := by
  have h' := tradeoff M hu hl hv hb hd he hT h
  have h₀ : 1 - 2*ε ≤ Real.sqrt (1 - Real.exp (-56*δ*B)) :=
    (le_max_right 0 _).trans (Real.le_sqrt_of_sq_le (by linarith only [h']))
  linarith only [h₀]

/-- Same bound and window convention as Confidence.confidence_floor_mean. -/
theorem confidence_floor_mean (hu : GroupLaw U) (hl : Lower U c)
    (hv : ‖v‖ = 1) (hb : ∀ τ : ℝ, 0 < τ → avgForm U c v τ ≤ B)
    (hd : 0 < δ) (he : 0 ≤ ε) (hT : 144*δ ≤ T) (h : Reads U M v T δ ε) :
    Real.exp (-56*δ*B) / 4 ≤ ε :=
  (h.pairs hu hv).confidence_floor_mean hu hl hv hb hd he hT

section Finite
variable {ι : Type} [Fintype ι] (D : Detector ι E)

open Classical in
private def reported (S : Set ℝ) := Finset.univ.filter (fun i => D.value i ∈ S)

private theorem reported_iff (S : Set ℝ) (i : ι) : i ∈ reported D S ↔ D.value i ∈ S := by
  simp [reported]

/-- Coarse graining a finite POVM by its actual real output values.
Repeated reported values are allowed. -/
def discrete : Measurement ℝ E where
  effect S := D.event (reported D S)
  total := by
    rw [show reported D univ = Finset.univ by ext; simp [reported_iff]]
    exact D.total
  self S _ := D.event_self _
  positive S _ x := (D.event_bounds _ x).1
  add := by
    classical
    intro S T _ _ h x
    have he : reported D (S ∪ T) = reported D S ∪ reported D T := by
      ext i
      simp only [reported_iff,Finset.mem_union,mem_union]
    have hd : Disjoint (reported D S) (reported D T) := by
      refine Finset.disjoint_left.mpr fun i hi hj => ?_
      exact disjoint_left.mp h ((reported_iff D S i).mp hi) ((reported_iff D T i).mp hj)
    rw [he,D.event_sum,D.event_sum,D.event_sum,Finset.sum_union hd]

theorem discrete_success (δ t : ℝ) (x : E) :
    success (discrete D) δ t x = D.success δ t x := by
  have h : reported D (interval δ t) = D.good δ t := by
    ext i
    rw [reported_iff,D.mem_good]
    rfl
  change (⟪x,D.event (reported D (interval δ t)) x⟫_ℂ).re = _
  rw [h]
  rfl

theorem discrete_reads : Reads U (discrete D) v T δ ε ↔ Confidence.Reads U D v T δ ε := by
  simp only [Reads,Confidence.Reads,discrete_success]

theorem finite_tradeoff (hu : GroupLaw U) (hl : Lower U c)
    (hv : ‖v‖ = 1) (hb : MeanBound U c v B)
    (hd : 0 < δ) (he : 0 ≤ ε) (hT : 144*δ ≤ T) (h : Confidence.Reads U D v T δ ε) :
    Real.exp (-56*δ*B) + (max 0 (1-2*ε))^2 ≤ 1 :=
  tradeoff (discrete D) hu hl hv hb hd he hT ((discrete_reads D).mpr h)

end Finite
#print axioms tradeoff
#print axioms binary_floor
#print axioms confidence_floor_mean
#print axioms discrete_success
#print axioms finite_tradeoff
end ADM.Slice.Confidence.Event
