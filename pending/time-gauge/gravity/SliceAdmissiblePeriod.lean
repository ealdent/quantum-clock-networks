import SliceAdmissibleField
import SliceDualSmooth

/-! # Smooth periodic metric determined by periodic normals -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace LocalAction
open ContinuousMeter Lorentz Torus
variable {Ω : Type} [TopologicalSpace Ω] {F : Ω → Frame} {t : ℝ}
  (H : SmoothFamily F) (hp : Periodic F spatial) (hc : ∀ x, jet (horizontal t) x ∈ Multi.common F)

omit [TopologicalSpace Ω] in
theorem horizontal_smooth_entry (hc : ∀ x, jet (horizontal t) x ∈ Multi.common F)
    (ξ : Ω) (v w : X) : ContDiff ℝ ∞ (fun x => (F ξ).g (t,x) (0,v) (0,w)) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  have hg := (Dual.ambient_smooth (Dual.covered_of_jet (hc x ξ))).comp x
    ((horizontal_smooth t).contDiffAt)
  exact (hg.clm_apply contDiffAt_const).clm_apply contDiffAt_const

include H hp

theorem derivative_period (ξ : Ω) {z : Jet} (hz : z ∈ Multi.common F) (i : I) :
    fderiv ℝ (F ξ).n (z + (spatial i,0)) = fderiv ℝ (F ξ).n z := by
  have he : (fun Z => (F ξ).n (Z + (spatial i,0))) =ᶠ[𝓝 z] (F ξ).n := by
    filter_upwards [H.open_common.mem_nhds hz] with Z hZ
    exact hp.normal i Z hZ ξ
  rw [← fderiv_comp_add_right]
  exact he.fderiv_eq

theorem up_period (ξ : Ω) {z : Jet} (hz : z ∈ Multi.common F) (i : I) :
    (F ξ).up (z + (spatial i,0)) = (F ξ).up z := by
  ext l : 1
  have he := (F ξ).dn_tilt ((hp.patch i _).mpr hz ξ) l
  rw [derivative_period H hp ξ hz,hp.normal i z hz ξ,(F ξ).dn_tilt (hz ξ),
    Prod.snd_add,add_zero] at he
  exact (spacelike_injective (g := (F ξ).g) ((F ξ).pos z (hz ξ))) he.symm

include hc in
theorem horizontal_period (ξ : Ω) (v w : X) (i : I) :
    Function.Periodic (fun x => (F ξ).g (t,x) (0,v) (0,w)) (step i) := by
  intro x
  have hx := (horizontal_mem hc).2.1.jet_shift i x
  have hu : (F ξ).up (jet (horizontal t) (x + step i)) =
      (F ξ).up (jet (horizontal t) x) := hx ▸ up_period H hp ξ (hc x) i
  have he := congrArg (fun L : Cov →L[ℝ] X => L.inverse v w) hu
  dsimp only at he
  rw [(recover_induced (hc _ ξ)).2,(recover_induced (hc _ ξ)).2,induced_apply,
    induced_apply] at he
  simp only [jet,horizontal_space,horizontal_apply] at he
  exact he
#print axioms horizontal_smooth_entry
#print axioms derivative_period
#print axioms up_period
#print axioms horizontal_period

end LocalAction

end ADM.Slice
