import GowdyVolumeSequenceBase

/-! # Recovering the projected vector from two vanishing probabilities -/
noncomputable section
namespace ADM.Gowdy.VolumeSequence
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open History VolumeProp VolumeFlow VolumeChannel VolumeCrossing
open Set MeasureTheory ArealWindow
open ArealFourier (tensor tensor_sub tensor_norm)
open scoped InnerProductSpace ENNReal

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable (A : Model E)

omit [CompleteSpace E] in
theorem event_neg {S : Set ℝ} (hs : MeasurableSet S) (x : Kin E) :
    event hs.compl x = x - event hs x := by
  apply Lp.ext
  filter_upwards [event_ae hs.compl x,Lp.coeFn_sub x (event hs x),event_ae hs x] with p h h' h''
  rw [h,h',Pi.sub_apply,h'']
  by_cases hp : p ∈ S <;> simp [hp]

theorem project_neg (e : Test) (x : Kin E) : project A e.neg x = x - project A e x := by
  change (slice A e.b).symm (event e.measurable.compl (slice A e.b x)) = _
  rw [event_neg,map_sub,LinearIsometryEquiv.symm_apply_apply,project]

theorem project_error (e : Test) (s : ℝ) (v : E) (g p : Weyl.H) :
    ‖project A e (encode s v g) - encode s v p‖ ≤
      ‖project A e (encode s v (g-p))‖ + ‖project A e.neg (encode s v p)‖ := by
  rw [encode_sub,project_sub,project_neg,norm_sub_rev (encode s v p)]
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _

theorem scalar_zero (d : ℝ → ℝ) (e : Test) (g : Weyl.H) :
    law (g - event (measurable d e) g) (window d e) = 0 ∧
    law (event (measurable d e) g) (window d e.neg) = 0 := by
  constructor
  · rw [law_apply (measurable d e),map_sub,event_idem,sub_self,norm_zero]
    norm_num
  · rw [show window d e.neg = (window d e)ᶜ from rfl,law_apply (measurable d e).compl,
      event_neg (measurable d e),event_idem,sub_self,norm_zero]
    norm_num

#print axioms event_neg
#print axioms project_neg
#print axioms project_error
#print axioms scalar_zero

end ADM.Gowdy.VolumeSequence
