import GowdyVolumeFlowHistory

/-! # A sharp causal lower bound on the propagation of volume probabilities -/
noncomputable section
namespace ADM.Gowdy.VolumeFlow
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open History MeasureTheory ArealWindow Set
open scoped InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
open scoped ComplexConjugate
variable {c t : ℝ} {f : ℝ → Kin E} {u v x z : Kin E} {P C : E →L[ℂ] E}

variable [CompleteSpace E]
open VolumeProp
variable (A : Model E)

theorem cone (a b c : ℝ) (hab : a ≤ b) (x : Kin E) :
    ‖left (c + 3/4*(b-a)) (ArealFourier.fourier ((history A).U a b x))‖^2 ≤
      ‖left c (ArealFourier.fourier x)‖^2 := by
  have h := antitone_all A a c x hab
  dsimp only at h
  rw [(dynamics A).self] at h
  rw [in_position,left_shift,add_sub_cancel_right,LinearIsometryEquiv.norm_map]
  exact h

theorem cone_le {a b c d : ℝ} (hab : a ≤ b) (hd : d ≤ c + 3/4*(b-a)) (x : Kin E) :
    ‖left d (ArealFourier.fourier ((history A).U a b x))‖^2 ≤
      ‖left c (ArealFourier.fourier x)‖^2 := by
  apply le_trans _ (cone A a b c hab x)
  exact pow_le_pow_left₀ (norm_nonneg _) (event_mono _ _ (Iic_subset_Iic.mpr hd) _) _

theorem antitone_position (c : ℝ) (x : Kin E) :
    Antitone (fun b => ‖left c (ArealFourier.fourier ((history A).U 0 b x))‖^2) := by
  intro a b hab
  have h := cone_le A hab (show c ≤ c+3/4*(b-a) by linarith) ((history A).U 0 a x)
  rw [(history A).comp] at h
  exact h

theorem no_return {a b c : ℝ} (hab : a ≤ b) {x : Kin E}
    (hx : left c (ArealFourier.fourier x) = 0) :
    left (c + 3/4*(b-a)) (ArealFourier.fourier ((history A).U a b x)) = 0 := by
  have h := cone A a b c hab x
  rw [hx,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)] at h
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg _)))

#print axioms cone
#print axioms cone_le
#print axioms antitone_position
#print axioms no_return

end ADM.Gowdy.VolumeFlow
