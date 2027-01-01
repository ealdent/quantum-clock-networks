import GowdyArealNestedBase

/-! # Uniform control of inner-coordinate tails across compact families -/

noncomputable section
namespace ADM.Gowdy.ArealNested
open History MeasureTheory Set Filter
open scoped Topology ENNReal InnerProductSpace
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 250000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {S T : Set ℝ}

open ArealWindow (lastEvent)

theorem event_mono (hS : MeasurableSet S) (hT : MeasurableSet T) (h : S ⊆ T)
    (x : Kin (Kin E)) : ‖event hS x‖ ≤ ‖event hT x‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [event_ae hS x,event_ae hT x] with ℓ hs ht
  rw [hs,ht]
  exact ArealWindow.event_mono hS hT h _

theorem event_le (hS : MeasurableSet S) (x : Kin (Kin E)) : ‖event hS x‖ ≤ ‖x‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [event_ae hS x] with ℓ h
  rw [h]
  exact ArealWindow.event_le hS _

theorem event_integral (hS : MeasurableSet S) (x : Kin (Kin E)) :
    ‖event hS x‖^2 = ∫ ℓ : ℝ, ‖ArealWindow.event hS (x ℓ)‖^2 := by
  rw [ArealSum.norm_sq_integral]
  apply integral_congr_ae
  filter_upwards [event_ae hS x] with ℓ h
  rw [h]

theorem event_norm_sq (hS : MeasurableSet S) (x : Kin (Kin E)) :
    ‖event hS x‖^2 = ∫ ℓ : ℝ, ∫ q in S, ‖x ℓ q‖^2 := by
  simp_rw [event_integral,ArealWindow.event_norm_sq]

/-- Decreasing events with empty intersection vanish strongly. -/
theorem event_vanish {ι : Type*} [Preorder ι] [Nonempty ι]
    [(atTop : Filter ι).IsCountablyGenerated] {A : ι → Set ℝ}
    (ha : ∀ i, MeasurableSet (A i)) (hm : Antitone A) (he : (⋂ i, A i) = ∅)
    (x : Kin (Kin E)) : Tendsto (fun i => ‖event (ha i) x‖) atTop (𝓝 0) := by
  have hi := (memLp_two_iff_integrable_sq_norm (Lp.memLp x).1).mp (Lp.memLp x)
  have h : Tendsto (fun i => ‖event (ha i) x‖^2) atTop (𝓝 (0 : ℝ)) := by
    simp_rw [event_integral]
    rw [← integral_zero ℝ ℝ (μ := volume)]
    refine tendsto_integral_filter_of_dominated_convergence (fun ℓ => ‖x ℓ‖^2)
      (Eventually.of_forall fun i => ?_) (Eventually.of_forall fun i => ?_) hi ?_
    · have hv := (Lp.memLp (event (ha i) x)).ae_eq (event_ae (ha i) x)
      exact (hv.1.norm.aemeasurable.pow_const 2).aestronglyMeasurable
    · exact ae_of_all _ fun ℓ => by
        rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (ArealWindow.event_le (ha i) (x ℓ)) 2
    · exact ae_of_all _ fun ℓ => by
        simpa only [zero_pow (by decide : 2 ≠ 0)] using
          (ArealWindow.event_vanish ha hm he (x ℓ)).pow 2
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using h.sqrt

theorem tail_mono {a b : ℝ} (h : a ≤ b) (x : Kin (Kin E)) :
    ‖event (lastEvent b) x‖ ≤ ‖event (lastEvent a) x‖ :=
  event_mono _ _ (fun _ hp => h.trans hp) x

theorem tail_zero (x : Kin (Kin E)) :
    Tendsto (fun W : ℝ => ‖event (lastEvent W) x‖) atTop (𝓝 0) := by
  refine event_vanish lastEvent (fun _ _ h _ hp => h.trans hp) ?_ x
  apply eq_empty_iff_forall_notMem.mpr
  intro p hp
  have h : |p| + 1 ≤ |p| := mem_iInter.mp hp (|p| + 1)
  linarith

theorem compact_tail {K : Set (Kin (Kin E))} (hK : IsCompact K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ W : ℝ, 0 < W ∧ ∀ x ∈ K, ‖event (lastEvent W) x‖ < δ := by
  let U (W : ℝ) := {x : Kin (Kin E) | ‖event (lastEvent W) x‖ < δ}
  have ho (W : ℝ) : IsOpen (U W) :=
    isOpen_lt (event (E := E) (lastEvent W)).continuous.norm continuous_const
  have hc : K ⊆ ⋃ W, U W := by
    intro x _
    exact mem_iUnion.mpr ((tail_zero x).eventually (gt_mem_nhds hδ)).exists
  have hm : Monotone U := fun _ _ h x hx => lt_of_le_of_lt (tail_mono h x) hx
  obtain ⟨W,hW⟩ := hK.elim_directed_cover U ho hc hm.directed_le
  exact ⟨max W 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    fun _ hx => hm (le_max_left _ _) (hW hx)⟩

#print axioms event_mono
#print axioms event_le
#print axioms event_integral
#print axioms event_norm_sq
#print axioms event_vanish
#print axioms tail_mono
#print axioms tail_zero
#print axioms compact_tail

end ADM.Gowdy.ArealNested
