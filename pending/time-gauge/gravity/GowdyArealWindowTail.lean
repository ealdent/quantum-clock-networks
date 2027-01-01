import GowdyArealWindowBase

/-! # Uniformly small distant position tails on compact sets

For each positive tolerance the sets of vectors with smaller tail
are open and increasing in the cutoff. A compact set is covered by
one such open set. -/

noncomputable section
namespace ADM.Gowdy.ArealWindow
open History MeasureTheory Set Filter
open scoped Topology ENNReal InnerProductSpace
set_option maxHeartbeats 760000
set_option synthInstance.maxHeartbeats 210000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {S T : Set ℝ}

/-- Continuity from above, in norm, for decreasing events with empty intersection. -/
theorem event_vanish {ι : Type*} [Preorder ι] [Nonempty ι]
    [(atTop : Filter ι).IsCountablyGenerated] {A : ι → Set ℝ}
    (ha : ∀ i, MeasurableSet (A i)) (hm : Antitone A) (he : (⋂ i, A i) = ∅)
    (x : Kin E) : Tendsto (fun i => ‖event (ha i) x‖) atTop (𝓝 0) := by
  have hi := (memLp_two_iff_integrable_sq_norm (Lp.memLp x).1).mp (Lp.memLp x)
  obtain ⟨i⟩ := ‹Nonempty ι›
  have h : Tendsto (fun i => ‖event (ha i) x‖^2) atTop (𝓝 (0 : ℝ)) := by
    simp_rw [event_norm_sq]
    simpa only [he,setIntegral_empty] using
      tendsto_setIntegral_of_antitone ha hm ⟨i,hi.integrableOn⟩
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using h.sqrt

theorem lastEvent (W : ℝ) : MeasurableSet {p : ℝ | W ≤ |p|} :=
  measurableSet_le measurable_const (show Measurable (fun p : ℝ => |p|) from continuous_abs.measurable)

theorem tail_mono {a b : ℝ} (h : a ≤ b) (x : Kin E) :
    ‖event (lastEvent b) x‖ ≤ ‖event (lastEvent a) x‖ :=
  event_mono _ _ (fun _ hp => h.trans hp) x

theorem tail_zero (x : Kin E) :
    Tendsto (fun W : ℝ => ‖event (lastEvent W) x‖) atTop (𝓝 0) := by
  refine event_vanish lastEvent (fun _ _ h _ hp => h.trans hp) ?_ x
  apply eq_empty_iff_forall_notMem.mpr
  intro p hp
  have h : |p| + 1 ≤ |p| := mem_iInter.mp hp (|p| + 1)
  linarith

theorem compact_tail {K : Set (Kin E)} (hK : IsCompact K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ W : ℝ, 0 < W ∧ ∀ x ∈ K, ‖event (lastEvent W) x‖ < δ := by
  let U (W : ℝ) := {x : Kin E | ‖event (lastEvent W) x‖ < δ}
  have ho (W : ℝ) : IsOpen (U W) :=
    isOpen_lt (event (E := E) (lastEvent W)).continuous.norm continuous_const
  have hc : K ⊆ ⋃ W, U W := by
    intro x _
    exact mem_iUnion.mpr ((tail_zero x).eventually (gt_mem_nhds hδ)).exists
  have hm : Monotone U := fun _ _ h x hx => lt_of_le_of_lt (tail_mono h x) hx
  obtain ⟨W,hW⟩ := hK.elim_directed_cover U ho hc hm.directed_le
  exact ⟨max W 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    fun _ hx => hm (le_max_left _ _) (hW hx)⟩

#print axioms event_vanish
#print axioms lastEvent
#print axioms tail_mono
#print axioms tail_zero
#print axioms compact_tail

end ADM.Gowdy.ArealWindow
