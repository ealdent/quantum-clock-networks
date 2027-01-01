import SplitWickDomainData
import SplitForm

/-! # The external Fourier symbols of the continuum ADM forms -/
noncomputable section
namespace ADM.SplitWick.Domain
open TorusSpace Wave SplitADM
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 900000
set_option maxRecDepth 3000

theorem external_eq (e : SplitADM.E) :
    ADM.Split.W.external (ADM.Split.W.target e) = fun T q => (avg (SplitADM.val (config T q) e) : ℂ) := by
  funext T q
  have he : ADM.Split.W.periodicData (Cube.synthesize T q) (Cube.synthesize_smooth T q) = config T q := by
    funext a
    apply eval_ext
    intro x
    exact (config_eval T q a x).symm
  rw [ADM.Split.W.external,he]
  rfl

theorem external_normal (f : R) : ADM.Split.W.external (ADM.Split.W.target (normal f)) = normalData f :=
  external_eq (normal f)

theorem encodes_normal (f : R) : Encodes Cube.scale (normalData f) (ADM.Split.W.form (normal f)) := by
  rw [← external_normal]
  exact ADM.Split.W.encodes _

#print axioms external_eq
#print axioms external_normal
#print axioms encodes_normal

end ADM.SplitWick.Domain
