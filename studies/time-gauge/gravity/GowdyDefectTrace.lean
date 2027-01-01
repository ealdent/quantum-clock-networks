import GowdyDefectBounds

/-! # The trace-reversed pairing and control of coefficient replacement -/
noncomputable section
namespace ADM.Gowdy.Defect
open Filter Set
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 215000
set_option synthInstance.maxSize 2250
set_option maxHeartbeats 1250000
set_option maxRecDepth 2300


/-- A bounded leading term with an error tending to zero jointly with the observation point. -/
structure Close (z : Point) (f g : Sample → ℝ) : Prop where
  bounded : Bdd z g
  small : Tendsto (fun y => f y - g y) (near z) (𝓝 0)

variable {z : Point} {f g F G : Sample → ℝ}

theorem Close.self (hf : Bdd z f) : Close z f f :=
  ⟨hf,by simpa using (tendsto_const_nhds (x:=(0:ℝ)) (f:=near z))⟩

theorem Close.left (h : Close z f g) : Bdd z f :=
  ((Bdd.of_limit h.small).add h.bounded).congr
    (Eventually.of_forall fun _ => sub_add_cancel _ _)

theorem Close.add (h : Close z f g) (H : Close z F G) :
    Close z (fun y => f y + F y) (fun y => g y + G y) := by
  have hl := h.small.add H.small
  rw [add_zero] at hl
  exact ⟨h.bounded.add H.bounded,hl.congr fun _ => by ring⟩

theorem Close.sub (h : Close z f g) (H : Close z F G) :
    Close z (fun y => f y - F y) (fun y => g y - G y) := by
  have hl := h.small.sub H.small
  rw [sub_zero] at hl
  exact ⟨h.bounded.sub H.bounded,hl.congr fun _ => by ring⟩

theorem Close.mul (h : Close z f g) (H : Close z F G) :
    Close z (fun y => f y * F y) (fun y => g y * G y) := by
  have hl := (h.left.times_zero H.small).add (H.bounded.times_zero h.small)
  rw [add_zero] at hl
  exact ⟨h.bounded.mul H.bounded,hl.congr fun _ => by ring⟩

theorem Close.div_const (h : Close z f g) (c : ℝ) :
    Close z (fun y => f y / c) (fun y => g y / c) := by
  simpa only [div_eq_mul_inv] using h.mul (.self (Bdd.const z c⁻¹))

theorem Close.sum {u v : Sample → Four → ℝ}
    (h : ∀ a, Close z (fun y => u y a) (fun y => v y a)) :
    Close z (fun y => ∑ a, u y a) (fun y => ∑ a, v y a) := by
  simp only [Fin.sum_univ_four]
  exact (((h 0).add (h 1)).add (h 2)).add (h 3)

/-- One quarter of the trace-reversed product of two mixed diagonal tensors. -/
def tracePair (u v : Four → ℝ) : ℝ :=
  ((∑ a, u a * v a) - ((∑ a, u a)*(∑ a, v a))/2)/4

theorem Close.pair {u v U V : Sample → Four → ℝ}
    (h : ∀ a, Close z (fun y => u y a) (fun y => v y a))
    (H : ∀ a, Close z (fun y => U y a) (fun y => V y a)) :
    Close z (fun y => tracePair (u y) (U y)) (fun y => tracePair (v y) (V y)) :=
  ((Close.sum (u:=fun y a => u y a * U y a) (v:=fun y a => v y a * V y a)
    (fun a => (h a).mul (H a))).sub (((Close.sum h).mul (Close.sum H)).div_const 2)).div_const 4

theorem diagonal_smooth {φ γ : Field} (hf : Smooth2 φ) (hg : Smooth2 γ) (a : Four) :
    Smooth2 (diagonalData φ γ a) := by
  unfold Smooth2 at *
  fin_cases a
  · exact (hg.sub hf).exp.neg
  · exact (hg.sub hf).exp
  · exact (contDiffOn_fst.pow 2).mul hf.neg.exp
  exact hf.exp

theorem rate_cont {φ γ : Field} (hf : Smooth2 φ) (hg : Smooth2 γ) (i a : Four) :
    ContinuousOn (rates φ γ i a) halfPlane := by
  have hp := (partial_smooth i hf).cont
  have hq := (partial_smooth i hg).cont
  fin_cases a
  · exact hq.sub hp
  · exact hq.sub hp
  · exact (continuousOn_const.div continuousOn_fst (fun _ hp => (show (0:ℝ) < _ from hp).ne')).sub hp
  exact hp

#print axioms Close.pair
#print axioms rate_cont

end ADM.Gowdy.Defect
