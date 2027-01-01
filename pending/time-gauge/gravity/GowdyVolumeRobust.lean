import GowdyVolumeRobustPhase

/-! # Two preparations exclude agreement after arbitrary scalar corrections -/
noncomputable section
namespace ADM.Gowdy.VolumeRobust
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Set MeasureTheory History VolumeProp VolumePhase VolumeStrong VolumeChannel
open VolumeFlow VolumeSequence VolumeSubtract
open VolumeCrossing (crossing)
open scoped InnerProductSpace ENNReal
variable {E : ℕ → Type} [∀ n, NormedAddCommGroup (E n)]
  [∀ n, InnerProductSpace ℂ (E n)] [∀ n, CompleteSpace (E n)]
  {A B : ∀ n, Model (E n)} {v w : ∀ n, E n} {s : ℕ → ℝ} {c t : ℝ}
variable (D : ∀ n, Cut (A n)) (F : ∀ n, Cut (B n))
  {R ε C : ℝ}

theorem locked (hv : ∀ n, ‖v n‖ = 1) (hs : Tendsto s atTop atTop)
    (hA : Concentrates A v s) (hB : Concentrates B v s)
    (hb : ∀ n, |action (A n) (v n) (s n) t| ≤ C ∧ |action (B n) (v n) (s n) t| ≤ C)
    (hε : 0 < ε) (hR : R < 1) (hu : Upper D F v s c t R) :
    ∀ᶠ n in atTop, (F n).action 0 t - (D n).action 0 t <
      (action (B n) (v n) (s n) t - action (A n) (v n) (s n) t + ε) * (s n)^2 := by
  by_contra h
  obtain ⟨φ,hφ,hh⟩ := extraction_of_frequently_atTop (not_eventually.mp h)
  exact obstruct (E := fun i => E (φ i)) (fun i => D (φ i)) (fun i => F (φ i))
    (v := fun i => v (φ i)) (s := s ∘ φ) (fun i => hv _) (hs.comp hφ.tendsto_atTop)
    (along hA hφ) (along hB hφ) (fun i => hb _) hε hR (hu.along hφ)
    (fun i => le_of_not_gt (hh i))

theorem incompatible (hv : ∀ n, ‖v n‖ = 1) (hw : ∀ n, ‖w n‖ = 1)
    (hs : Tendsto s atTop atTop)
    (hAv : Concentrates A v s) (hBv : Concentrates B v s)
    (hAw : Concentrates A w s) (hBw : Concentrates B w s)
    (hb : ∀ n, |action (A n) (v n) (s n) t| ≤ C ∧ |action (B n) (v n) (s n) t| ≤ C)
    (hc : ∀ n, |action (A n) (w n) (s n) t| ≤ C ∧ |action (B n) (w n) (s n) t| ≤ C)
    (hε : 0 < ε)
    (hgap : ∀ n, action (A n) (w n) (s n) t - action (B n) (w n) (s n) t + ε ≤
      action (A n) (v n) (s n) t - action (B n) (v n) (s n) t)
    (hR : R < 1) (hu : Upper D F v s c t R)
    (hz : Upper F D w s c t R) : False := by
  have h₁ := locked D F hv hs hAv hBv hb (half_pos hε) hR hu
  have h₂ := locked F D hw hs hBw hAw (fun n => (hc n).symm) (half_pos hε) hR hz
  obtain ⟨i,hi,hj⟩ := (h₁.and h₂).exists
  have hk := mul_le_mul_of_nonneg_right (hgap i) (sq_nonneg (s i))
  linarith only [hi,hj,hk]

theorem maximal (hv : ∀ n, ‖v n‖ = 1) (hw : ∀ n, ‖w n‖ = 1)
    (hs : Tendsto s atTop atTop)
    (hAv : Concentrates A v s) (hBv : Concentrates B v s)
    (hAw : Concentrates A w s) (hBw : Concentrates B w s)
    (hb : ∀ n, |action (A n) (v n) (s n) t| ≤ C ∧ |action (B n) (v n) (s n) t| ≤ C)
    (hc : ∀ n, |action (A n) (w n) (s n) t| ≤ C ∧ |action (B n) (w n) (s n) t| ≤ C)
    (hε : 0 < ε)
    (hgap : ∀ n, action (A n) (w n) (s n) t - action (B n) (w n) (s n) t + ε ≤
      action (A n) (v n) (s n) t - action (B n) (v n) (s n) t)
    (c : ℝ) :
    Tendsto (fun n => gap (D n) (F n) c t) atTop (𝓝 1) := by
  apply tendsto_order.mpr
  constructor
  · intro r hr
    by_contra h
    obtain ⟨φ,hφ,hh⟩ := extraction_of_frequently_atTop (not_eventually.mp h)
    exact incompatible (E := fun i => E (φ i)) (fun i => D (φ i)) (fun i => F (φ i))
      (v := fun i => v (φ i)) (w := fun i => w (φ i)) (s := s ∘ φ)
      (fun i => hv _) (fun i => hw _) (hs.comp hφ.tendsto_atTop)
      (along hAv hφ) (along hBv hφ) (along hAw hφ) (along hBw hφ)
      (fun i => hb _) (fun i => hc _) hε (fun i => hgap _) hr (c := c)
      (upper_of_gap _ _ (fun i => hv _) (fun i => le_of_not_gt (hh i)))
      (upper_of_gap _ _ (fun i => hw _)
        (fun i => (gap_comm _ _ c t).trans_le (le_of_not_gt (hh i))))
  · exact fun r hr => Eventually.of_forall fun n => (gap_le (D n) (F n) c t).trans_lt hr

#print axioms locked
#print axioms incompatible
#print axioms maximal

end ADM.Gowdy.VolumeRobust
