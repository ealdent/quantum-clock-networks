import GowdyVolumeUVShearGenerator
import GowdyVolumeUVDress

/-! # The full infinite product in the sheared variables -/
noncomputable section
namespace ADM.Gowdy.VolumeUV
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Product (Op Vacuum Space cutoff)
open VolumeUVProduct (Admissible implement implement_tendsto)
open Weyl (phase phase_add phase_norm phase_zero phase_cont)
open scoped InnerProductSpace ComplexConjugate

theorem smoothAdmissible (k a b : ℝ) : Admissible ground (smoothSite k a b) :=
  ((atSite_admissible k a).inverse.trans (admissible k a b)).trans (atSite_admissible k b)

def smoothTower (k a b : ℝ) : Op Radiation :=
  implement ground (smoothSite k a b) (smoothAdmissible k a b)

theorem smoothTower_tendsto (k a b : ℝ) (x : Radiation) :
    Tendsto (fun N => cutoff ground (smoothSite k a b) N x) atTop (𝓝 (smoothTower k a b x)) :=
  implement_tendsto _ _ (smoothAdmissible k a b) _

theorem smoothTower_apply (k a b : ℝ) (x : Radiation) :
    smoothTower k a b x = chart k b (tower k a b ((chart k a).symm x)) := by
  let M := fun n => ((atSite k a n).symm.trans (dressed k a b n))
  have hm : Admissible ground M := (atSite_admissible k a).inverse.trans (admissible k a b)
  have hw : tower k a b ((chart k a).symm x) = implement ground M hm x := by
    rw [chart,VolumeUVProduct.implement_symm]
    exact VolumeUVProduct.implement_comp ground _ _ _ (atSite_admissible k a).inverse
      (admissible k a b) hm (fun _ _ => rfl) x
  rw [hw]
  exact (VolumeUVProduct.implement_comp ground _ _ _ hm (atSite_admissible k b)
    (smoothAdmissible k a b) (fun _ _ => rfl) x).symm

theorem smoothTower_self (k a : ℝ) (x : Radiation) :
    smoothTower k a a x = x := by
  rw [smoothTower_apply,tower_self,LinearIsometryEquiv.apply_symm_apply]

theorem smoothTower_comp (k a b c : ℝ) (x : Radiation) :
    smoothTower k b c (smoothTower k a b x) = smoothTower k a c x := by
  simp only [smoothTower_apply,LinearIsometryEquiv.symm_apply_apply,tower_comp]

theorem smoothSite_continuous (k a : ℝ) (n : ℕ) (x : Oscillator) :
    Continuous (fun b => smoothSite k a b n x) := by
  let y := (atSite k a n).symm x
  have hd : Continuous (fun t => dressed k a t n y) := by
    by_cases hk : k = 0
    · subst k
      simp only [dressed_zero]
      exact continuous_const
    apply continuous_iff_continuousAt.mpr
    intro b
    have hi := (dressed_continuousAt (p := (k,a,b)) hk n y).comp
      (f := fun t : ℝ => (k,a,t)) (x := b) (by fun_prop)
    exact hi
  have hg : Continuous (fun t => shearRate (omega k n) t) := by unfold shearRate; fun_prop
  have hu := centered_joint.comp (hg.prodMk hd)
  simp only [smoothSite_apply]
  exact hu

#print axioms smoothAdmissible
#print axioms smoothTower
#print axioms smoothTower_tendsto
#print axioms smoothTower_apply
#print axioms smoothTower_self
#print axioms smoothTower_comp
#print axioms smoothSite_continuous

end ADM.Gowdy.VolumeUV
