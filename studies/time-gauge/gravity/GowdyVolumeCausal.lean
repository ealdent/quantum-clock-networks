import GowdyVolumeCausalBase

/-! # Finite propagation of volume-chart data on the log-area line -/
noncomputable section
namespace ADM.Gowdy.VolumeCausal
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open History MeasureTheory Set VolumeFlow VolumeProp VolumeTrace VolumeCrossing
open VolumeChart VolumeCurrent VolumeUnitary ArealWindow
open scoped InnerProductSpace ENNReal
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {A : Model E} (G : Factor A F) {a b c d : ℝ}

omit [CompleteSpace E] in
theorem confine {x : Kin E} :
    event (measurableSet_Ioc (a := a) (b := b)) x = x ↔
    ‖left a x‖^2 = 0 ∧ ‖left b x‖^2 = ‖x‖^2 := by
  have hi : Ioc a b = Ioi a ∩ Iic b := by ext y; exact Iff.rfl
  have h₁ : Ioi a ∩ Ioc a b = Ioc a b := inter_eq_self_of_subset_right (fun _ h => h.1)
  have h₂ : Iic b ∩ Ioc a b = Ioc a b := inter_eq_self_of_subset_right (fun _ h => h.2)
  have hp := partition a x
  constructor
  · intro hx
    have h₃ : right a x = x := by
      rw [right,← hx,event_inter]
      simp only [h₁]
    have h₄ : left b x = x := by
      rw [left,← hx,event_inter]
      simp only [h₂]
    rw [h₃] at hp
    exact ⟨by linarith,by rw [h₄]⟩
  · rintro ⟨hl,hr⟩
    have ha := event_fixed (measurableSet_Ioi (a := a)) (v := x) (by
      change ‖right a x‖^2 = _
      linarith)
    have hb := event_fixed (measurableSet_Iic (a := b)) (v := x) hr
    have he := event_inter (measurableSet_Ioi (a := a)) (measurableSet_Iic (a := b)) x
    simp only [hb,ha,← hi] at he
    exact he.symm

/-- The support can move forward by at most four thirds of elapsed volume time. -/
theorem window {X : Data G} (h : c ≤ d)
    (hx : event (measurableSet_Ioc (a := a) (b := b)) X.val = X.val) :
    event (measurableSet_Ioc (a := a) (b := b + 4/3*(d-c))) (move G c d X).val =
      (move G c d X).val := by
  obtain ⟨hl,hr⟩ := confine.mp hx
  rw [confine]
  have hh := forward G h b X
  have he : ‖(move G c d X).val‖ = ‖X.val‖ := (move G c d).norm_map _
  rw [hr,← he] at hh
  exact ⟨le_antisymm ((no_retreat G h a X).trans_eq hl) (sq_nonneg _),
    le_antisymm (pow_le_pow_left₀ (norm_nonneg _) (event_le _ _) 2) hh⟩

theorem reverse_window {X : Data G} (h : d ≤ c)
    (hx : event (measurableSet_Ioc (a := a) (b := b)) X.val = X.val) :
    event (measurableSet_Ioc (a := a + 4/3*(d-c)) (b := b)) (move G c d X).val =
      (move G c d X).val := by
  obtain ⟨hl,hr⟩ := confine.mp hx
  rw [confine]
  have hh := no_advance G h b X
  have he : ‖(move G c d X).val‖ = ‖X.val‖ := (move G c d).norm_map _
  rw [hr,← he] at hh
  exact ⟨le_antisymm ((backward G h a X).trans_eq hl) (sq_nonneg _),
    le_antisymm (pow_le_pow_left₀ (norm_nonneg _) (event_le _ _) 2) hh⟩

#print axioms confine
#print axioms window
#print axioms reverse_window

end ADM.Gowdy.VolumeCausal
