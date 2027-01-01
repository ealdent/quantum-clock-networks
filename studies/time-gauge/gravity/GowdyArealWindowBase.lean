import GowdyHistoryShift

/-! # Position projections on Hilbert-valued L² histories

The event for a measurable set keeps the whole fibre on that set.
The induced measure is finite for arbitrary input vectors and has
mass one on the unit sphere. -/

noncomputable section
namespace ADM.Gowdy.ArealWindow
open History MeasureTheory Set Filter
open scoped Topology ENNReal InnerProductSpace
set_option maxHeartbeats 760000
set_option synthInstance.maxHeartbeats 210000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {S T : Set ℝ}

private def cut (hS : MeasurableSet S) (x : Kin E) : Kin E :=
  ((Lp.memLp x).indicator hS).toLp _

omit [InnerProductSpace ℂ E] in
private theorem cut_ae (hS : MeasurableSet S) (x : Kin E) :
    ⇑(cut hS x) =ᵐ[volume] S.indicator ⇑x :=
  ((Lp.memLp x).indicator hS).coeFn_toLp

/-- Projection onto the Borel event S in the real coordinate. -/
def event (hS : MeasurableSet S) : Kin E →L[ℂ] Kin E where
  toFun := cut hS
  map_add' x y := by
    apply Lp.ext
    filter_upwards [cut_ae hS (x+y),cut_ae hS x,cut_ae hS y,Lp.coeFn_add x y,
      Lp.coeFn_add (cut hS x) (cut hS y)] with p h₁ h₂ h₃ h₄ h₅
    rw [h₁,h₅,Pi.add_apply,h₂,h₃]
    by_cases hp : p ∈ S
    · rw [indicator_of_mem hp,indicator_of_mem hp,indicator_of_mem hp,h₄,Pi.add_apply]
    simp [hp]
  map_smul' a x := by
    rw [RingHom.id_apply]
    apply Lp.ext
    filter_upwards [cut_ae hS (a • x),cut_ae hS x,Lp.coeFn_smul a x,
      Lp.coeFn_smul a (cut hS x)] with p h₁ h₂ h₃ h₄
    rw [h₁,h₄,Pi.smul_apply,h₂]
    by_cases hp : p ∈ S <;> simp [hp,h₃]
  cont := by
    apply LipschitzWith.continuous (K := 1)
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [NNReal.coe_one,one_mul,dist_eq_norm,dist_eq_norm]
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [Lp.coeFn_sub (cut hS x) (cut hS y),Lp.coeFn_sub x y,cut_ae hS x,
      cut_ae hS y] with p h₁ h₂ h₃ h₄
    rw [h₁,h₂,Pi.sub_apply,Pi.sub_apply,h₃,h₄]
    by_cases hp : p ∈ S <;> simp [hp]

theorem event_ae (hS : MeasurableSet S) (x : Kin E) :
    ⇑(event hS x) =ᵐ[volume] S.indicator ⇑x := cut_ae hS x

theorem event_inner (hS : MeasurableSet S) (x y : Kin E) :
    ⟪event hS x,y⟫_ℂ = ⟪x,event hS y⟫_ℂ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [event_ae hS x,event_ae hS y] with p hx hy
  by_cases hp : p ∈ S <;> simp [hx,hy,hp]

theorem event_adjoint [CompleteSpace E] (hS : MeasurableSet S) :
    ContinuousLinearMap.adjoint (event (E := E) hS) = event hS :=
  ((ContinuousLinearMap.eq_adjoint_iff _ _).mpr (event_inner hS)).symm

theorem event_inter (hS : MeasurableSet S) (hT : MeasurableSet T) (x : Kin E) :
    event hS (event hT x) = event (hS.inter hT) x := by
  apply Lp.ext
  filter_upwards [event_ae hS (event hT x),event_ae hT x,event_ae (hS.inter hT) x]
    with p h₁ h₂ h₃
  by_cases hs : p ∈ S <;> by_cases ht : p ∈ T <;> simp [hs,ht,h₁,h₂,h₃]

theorem event_idem (hS : MeasurableSet S) (x : Kin E) :
    event hS (event hS x) = event hS x := by
  simpa only [inter_self] using event_inter hS hS x

theorem event_univ (x : Kin E) : event MeasurableSet.univ x = x := by
  apply Lp.ext
  simpa only [indicator_univ] using event_ae MeasurableSet.univ x

theorem event_empty (x : Kin E) : event MeasurableSet.empty x = 0 := by
  apply Lp.ext
  filter_upwards [event_ae MeasurableSet.empty x,Lp.coeFn_zero E 2 (volume : Measure ℝ)]
    with p hp hz
  rw [hp,hz]
  simp

theorem event_mono (hS : MeasurableSet S) (hT : MeasurableSet T) (h : S ⊆ T)
    (x : Kin E) : ‖event hS x‖ ≤ ‖event hT x‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [event_ae hS x,event_ae hT x] with p hs ht
  by_cases hp : p ∈ S
  · simp [hs,ht,hp,h hp]
  simp [hs,hp]

theorem event_le (hS : MeasurableSet S) (x : Kin E) : ‖event hS x‖ ≤ ‖x‖ := by
  simpa only [event_univ] using event_mono hS MeasurableSet.univ (subset_univ _) x

theorem event_coefficient (hS : MeasurableSet S) (x y : Kin E) :
    ⟪x,event hS y⟫_ℂ = ∫ p in S, ⟪x p,y p⟫_ℂ := by
  rw [L2.inner_def,← integral_indicator hS]
  apply integral_congr_ae
  filter_upwards [event_ae hS y] with p hy
  by_cases hp : p ∈ S <;> simp [hp,hy]

theorem event_norm_sq (hS : MeasurableSet S) (x : Kin E) :
    ‖event hS x‖^2 = ∫ p in S, ‖x p‖^2 := by
  apply Complex.ofReal_injective
  refine Eq.trans (b := ⟪event hS x,event hS x⟫_ℂ) ?_ ?_
  · rw [Complex.ofReal_pow]
    exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (event hS x)).symm
  rw [event_inner,event_idem,event_coefficient,← integral_complex_ofReal]
  apply integral_congr_ae
  exact ae_of_all _ fun p => by
    dsimp only
    rw [Complex.ofReal_pow]
    exact inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (x p)

def law (x : Kin E) : Measure ℝ :=
  volume.withDensity (fun p => ENNReal.ofReal (‖x p‖^2))

theorem law_apply (hS : MeasurableSet S) (x : Kin E) :
    law x S = ENNReal.ofReal (‖event hS x‖^2) := by
  have hi := (memLp_two_iff_integrable_sq_norm (Lp.memLp x).1).mp (Lp.memLp x)
  rw [law,withDensity_apply _ hS,event_norm_sq,
    ← ofReal_integral_eq_lintegral_ofReal (hi.integrableOn (s := S))
      (ae_of_all _ fun p => sq_nonneg _)]

theorem law_univ (x : Kin E) : law x univ = ENNReal.ofReal (‖x‖^2) := by
  rw [law_apply MeasurableSet.univ,event_univ]

theorem law_probability {x : Kin E} (hx : ‖x‖ = 1) : IsProbabilityMeasure (law x) := by
  rw [isProbabilityMeasure_iff,law_univ,hx,one_pow,ENNReal.ofReal_one]

#print axioms event
#print axioms event_ae
#print axioms event_inner
#print axioms event_adjoint
#print axioms event_inter
#print axioms event_idem
#print axioms event_univ
#print axioms event_empty
#print axioms event_mono
#print axioms event_le
#print axioms event_coefficient
#print axioms event_norm_sq
#print axioms law
#print axioms law_apply
#print axioms law_univ
#print axioms law_probability

end ADM.Gowdy.ArealWindow
