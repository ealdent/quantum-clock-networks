import GowdyArealNestedTail

/-! # Orthogonal projection laws on the inner coordinate

The inner-coordinate projections commute also with events on the
outer scale. -/

noncomputable section
namespace ADM.Gowdy.ArealNested
open History MeasureTheory Set Filter
open scoped Topology ENNReal InnerProductSpace
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 250000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {S T : Set ℝ}

theorem event_inner (hS : MeasurableSet S) (x y : Kin (Kin E)) :
    ⟪event hS x,y⟫_ℂ = ⟪x,event hS y⟫_ℂ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [event_ae hS x,event_ae hS y] with ℓ hx hy
  rw [hx,hy,ArealWindow.event_inner]

private theorem symmetric_adjoint {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A : H →L[ℂ] H) (h : ∀ x y, ⟪A x,y⟫_ℂ = ⟪x,A y⟫_ℂ) :
    ContinuousLinearMap.adjoint A = A :=
  ((ContinuousLinearMap.eq_adjoint_iff A A).mpr h).symm

theorem event_adjoint [CompleteSpace E] (hS : MeasurableSet S) :
    ContinuousLinearMap.adjoint (event (E := E) hS) = event hS :=
  symmetric_adjoint (H := Kin (Kin E)) (event (E := E) hS) (event_inner (E := E) hS)

theorem event_inter (hS : MeasurableSet S) (hT : MeasurableSet T) (x : Kin (Kin E)) :
    event hS (event hT x) = event (hS.inter hT) x := by
  apply Lp.ext
  filter_upwards [event_ae hS (event hT x),event_ae hT x,event_ae (hS.inter hT) x]
    with ℓ h₁ h₂ h₃
  rw [h₁,h₂,h₃,ArealWindow.event_inter]

theorem event_idem (hS : MeasurableSet S) (x : Kin (Kin E)) :
    event hS (event hS x) = event hS x := by
  simpa only [inter_self] using event_inter hS hS x

theorem event_univ (x : Kin (Kin E)) : event MeasurableSet.univ x = x := by
  apply Lp.ext
  filter_upwards [event_ae MeasurableSet.univ x] with ℓ h
  rw [h,ArealWindow.event_univ]

theorem event_empty (x : Kin (Kin E)) : event MeasurableSet.empty x = 0 := by
  apply Lp.ext
  filter_upwards [event_ae MeasurableSet.empty x,Lp.coeFn_zero (Kin E) 2 (volume : Measure ℝ)]
    with ℓ h hz
  rw [h,hz,ArealWindow.event_empty]
  rfl

theorem event_disjoint (hS : MeasurableSet S) (hT : MeasurableSet T) (hd : Disjoint S T)
    (x : Kin (Kin E)) : event hS (event hT x) = 0 := by
  simpa only [disjoint_iff_inter_eq_empty.mp hd,event_empty] using event_inter hS hT x

theorem event_orthogonal (hS : MeasurableSet S) (hT : MeasurableSet T) (hd : Disjoint S T)
    (x y : Kin (Kin E)) : ⟪event hS x,event hT y⟫_ℂ = 0 := by
  rw [event_inner,event_disjoint hS hT hd,inner_zero_right]

theorem event_coefficient (hS : MeasurableSet S) (x y : Kin (Kin E)) :
    ⟪x,event hS y⟫_ℂ = ∫ ℓ : ℝ, ∫ q in S, ⟪x ℓ q,y ℓ q⟫_ℂ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [event_ae hS y] with ℓ hy
  rw [hy,ArealWindow.event_coefficient]

theorem event_outer (hS : MeasurableSet S) (hT : MeasurableSet T) (x : Kin (Kin E)) :
    event hS (ArealWindow.event hT x) = ArealWindow.event hT (event hS x) := by
  apply Lp.ext
  filter_upwards [event_ae hS (ArealWindow.event hT x),ArealWindow.event_ae hT x,
    ArealWindow.event_ae hT (event hS x),event_ae hS x] with ℓ h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₃]
  by_cases h : ℓ ∈ T
  · rw [indicator_of_mem h,indicator_of_mem h,h₄]
  rw [indicator_of_notMem h,indicator_of_notMem h,map_zero]

#print axioms event_inner
#print axioms event_adjoint
#print axioms event_inter
#print axioms event_idem
#print axioms event_univ
#print axioms event_empty
#print axioms event_disjoint
#print axioms event_orthogonal
#print axioms event_coefficient
#print axioms event_outer

end ADM.Gowdy.ArealNested
