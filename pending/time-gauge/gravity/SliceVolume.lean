import SliceVolumeArc

/-! # Volume of the periodic near-coincidence set for six lapse tests -/
noncomputable section
namespace ADM.Slice
open MeasureTheory Set
open scoped Real
set_option maxHeartbeats 600000

/-- Within the marked fundamental cell, both sine and cosine differences of
each coordinate are at most r. -/
def coneCell (x : X) (r : ℝ) : Set X :=
  {y ∈ slopeBox | ∀ i : Fin 3, |Real.sin (x i) - Real.sin (y i)| ≤ r ∧
    |Real.cos (x i) - Real.cos (y i)| ≤ r}

theorem isClosed_coneCell (x : X) (r : ℝ) : IsClosed (coneCell x r) := by
  unfold coneCell slopeBox
  rw [setOf_and, setOf_forall]
  apply isClosed_Icc.inter
  apply isClosed_iInter
  intro i
  rw [setOf_and]
  exact (isClosed_le (continuous_const.sub (Real.continuous_sin.comp (continuous_apply i))).abs continuous_const).inter
    (isClosed_le (continuous_const.sub (Real.continuous_cos.comp (continuous_apply i))).abs continuous_const)

theorem measurableSet_coneCell (x : X) (r : ℝ) : MeasurableSet (coneCell x r) :=
  (isClosed_coneCell x r).measurableSet

theorem coneCell_eq_pi (x : X) (r : ℝ) :
    coneCell x r = pi univ (fun i => coneArc (x i) r) := by
  ext y
  constructor
  · intro hy i _
    exact ⟨⟨hy.1.1 i, hy.1.2 i⟩, hy.2 i⟩
  · intro hy
    exact ⟨⟨fun i => (hy i (mem_univ i)).1.1, fun i => (hy i (mem_univ i)).1.2⟩,
      fun i => (hy i (mem_univ i)).2⟩

/-- Explicit constant for the ordinary, unnormalized Lebesgue measure on ℝ³. -/
theorem coneCell_volume_le {x : X} (hx : x ∈ slopeBox) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (coneCell x r) ≤ (2*π / Real.sqrt 2)^3 * r^3 := by
  rw [coneCell_eq_pi, measureReal_def, volume_pi_pi, ENNReal.toReal_prod]
  calc
    _ ≤ ∏ _ : Fin 3, ((2*π / Real.sqrt 2) * r) :=
      Finset.prod_le_prod (fun _ _ => ENNReal.toReal_nonneg)
        (fun i _ => coneArc_volume ⟨hx.1 i, hx.2 i⟩ hr)
    _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow]

theorem coneCell_volume : ∃ C : ℝ, 0 < C ∧ ∀ x ∈ slopeBox, ∀ r : ℝ, 0 ≤ r →
    volume.real (coneCell x r) ≤ C * r^3 :=
  ⟨(2*π / Real.sqrt 2)^3, by positivity, fun _ hx _ hr => coneCell_volume_le hx hr⟩

#print axioms measurableSet_coneCell
#print axioms coneCell_volume_le
#print axioms coneCell_volume
end ADM.Slice
