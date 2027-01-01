import GowdyArealHardySelect

/-! # Transfer to strictly negative frequencies by a Borel time event

For a sufficiently negative translate, the positive part has arbitrarily
small norm. The large coefficient obtained from its time representation
must therefore come from the negative half-line. -/

noncomputable section
namespace ADM.Gowdy.ArealHardy
open History MeasureTheory Set Filter ArealEnergy ArealFourier ArealWindow
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1000000
set_option maxRecDepth 2800

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem pos_shift_le (x : Kin E) (W : ℝ) :
    ‖pos (shift (-W) x)‖ ≤ ‖event (lastEvent W) x‖ := by
  have h : ∀ᵐ k : ℝ, ‖shift (-W) x k‖ = ‖x (k- -W)‖ :=
    (shift_ae (-W) x).mono fun _ hk => congrArg norm hk
  unfold pos
  rw [event_translate _ (-W) h]
  refine event_mono _ _ (fun k hk => ?_) x
  change 0 < k + -W at hk
  exact (show W ≤ k by linarith).trans (le_abs_self k)

theorem inner_bound {u v : Kin E} (hu : ‖u‖ = 1) (hv : ‖v‖ ≤ 1) :
    ‖⟪u,v⟫_ℂ‖ ≤ ‖pos u‖ + ‖neg v‖ := by
  have hi : ⟪u,v⟫_ℂ = ⟪pos u,v⟫_ℂ + ⟪u,neg v⟫_ℂ := by
    rw [pos_inner,← inner_add_right,pos_add_neg]
  rw [hi]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (norm_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hv)
  · exact (norm_inner_le_norm _ _).trans_eq (by rw [hu,one_mul])

variable [CompleteSpace E]

/-- An energy tail estimate with no positivity hypothesis on the initial input. -/
theorem leakage_tail {x : Kin E} (hx : ‖x‖ = 1) (W : ℝ) :
    ∃ (S : Set ℝ) (hS : MeasurableSet S),
      1/4 ≤ ‖event (lastEvent W) x‖ + ‖neg (read hS x)‖ := by
  obtain ⟨S,hS,h⟩ := translate_coefficient hx (-W)
  refine ⟨S,hS,h.trans ?_⟩
  have hu : ‖shift (-W) x‖ = 1 := ((shift (-W)).norm_map x).trans hx
  have hv := (read_le hS x).trans_eq hx
  exact (inner_bound hu hv).trans (add_le_add (pos_shift_le x W) le_rfl)

theorem leakage {x : Kin E} (hx : ‖x‖ = 1) {c : ℝ} (hc : c < 1/4) :
    ∃ (S : Set ℝ) (hS : MeasurableSet S), c < ‖neg (read hS x)‖ := by
  obtain ⟨W,hW⟩ := ((tail_zero x).eventually (gt_mem_nhds (sub_pos.mpr hc))).exists
  obtain ⟨S,hS,h⟩ := leakage_tail hx W
  exact ⟨S,hS,by linarith⟩

private theorem trunc_error {S T : Set ℝ} (hS : MeasurableSet S) (hT : MeasurableSet T)
    (x : Kin E) :
    ‖neg (read hS x)‖ ≤ ‖event hT (fourier.symm x)‖ + ‖neg (read (hS.diff hT) x)‖ := by
  have he : event hS (fourier.symm x) - event (hS.diff hT) (fourier.symm x) =
      event hS (event hT (fourier.symm x)) := by
    rw [event_inter]
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (event hS (fourier.symm x))
        (event (hS.diff hT) (fourier.symm x)),
      event_ae hS (fourier.symm x),event_ae (hS.diff hT) (fourier.symm x),
      event_ae (hS.inter hT) (fourier.symm x)] with q h h₁ h₂ h₃
    rw [h,Pi.sub_apply,h₁,h₂,h₃]
    by_cases hs : q ∈ S <;> by_cases ht : q ∈ T <;> simp [hs,ht]
  refine (norm_le_norm_sub_add (neg (read hS x)) (neg (read (hS.diff hT) x))).trans
    (add_le_add ?_ le_rfl)
  rw [← map_sub,read_apply,read_apply,← map_sub,he]
  exact (event_le _ _).trans ((fourier.norm_map _).trans_le (event_le hS _))

/-- Bounded events suffice. The choice of event may depend on the input. -/
theorem bounded_leakage {x : Kin E} (hx : ‖x‖ = 1) {c : ℝ} (hc : c < 1/4) :
    ∃ (S : Set ℝ) (hS : MeasurableSet S), Bornology.IsBounded S ∧ c < ‖neg (read hS x)‖ := by
  obtain ⟨S,hS,h⟩ := leakage hx hc
  obtain ⟨W,hW⟩ :=
    ((tail_zero (fourier.symm x)).eventually (gt_mem_nhds (sub_pos.mpr h))).exists
  refine ⟨_,hS.diff (lastEvent W),?_,?_⟩
  · refine (isCompact_Icc (a := -W) (b := W)).isBounded.subset ?_
    intro q hq
    have hlt : |q| < W := not_le.mp hq.2
    exact abs_le.mp hlt.le
  linarith [trunc_error hS (lastEvent W) x]

#print axioms pos_shift_le
#print axioms inner_bound
#print axioms leakage_tail
#print axioms leakage
#print axioms bounded_leakage

end ADM.Gowdy.ArealHardy
