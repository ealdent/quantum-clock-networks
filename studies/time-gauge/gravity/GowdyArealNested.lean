import GowdyArealNestedCount

/-! # Statistics of a position observation in a superposition of scales

On the unit sphere the squared projection norms define a probability
measure on the inner real coordinate. -/

noncomputable section
namespace ADM.Gowdy.ArealNested
open History MeasureTheory Set Filter
open scoped Topology ENNReal InnerProductSpace
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 250000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {S T : Set ℝ}

/-- The Borel measure of the inner real coordinate, summed across scales. -/
def law (x : Kin (Kin E)) : Measure ℝ :=
  Measure.ofMeasurable (fun _ hS => ENNReal.ofReal (‖event hS x‖^2))
    (by simp [event_empty]) (by
      intro A hA hd
      have hs := event_countable_sq A hA hd x
      dsimp only
      rw [← hs.tsum_eq,ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hs.summable])

theorem law_apply (hS : MeasurableSet S) (x : Kin (Kin E)) :
    law x S = ENNReal.ofReal (‖event hS x‖^2) :=
  Measure.ofMeasurable_apply S hS

theorem law_univ (x : Kin (Kin E)) : law x univ = ENNReal.ofReal (‖x‖^2) := by
  rw [law_apply MeasurableSet.univ,event_univ]

theorem law_probability {x : Kin (Kin E)} (hx : ‖x‖ = 1) : IsProbabilityMeasure (law x) := by
  rw [isProbabilityMeasure_iff,law_univ,hx,one_pow,ENNReal.ofReal_one]

theorem law_translate (a : ℝ) {x y : Kin (Kin E)}
    (h : ∀ᵐ ℓ : ℝ, ∀ᵐ q : ℝ, ‖y ℓ q‖ = ‖x ℓ (q-a)‖) :
    law y = (law x).map (fun q : ℝ => q+a) := by
  have hm : Measurable (fun q : ℝ => q+a) := (continuous_id.add continuous_const).measurable
  ext S hS
  rw [Measure.map_apply hm hS,law_apply hS,law_apply (hS.preimage hm),event_translate hS a h]

#print axioms law
#print axioms law_apply
#print axioms law_univ
#print axioms law_probability
#print axioms law_translate

end ADM.Gowdy.ArealNested
