import GowdyVolumeRigidMove

/-! # Non-saturation from distinct instantaneous kernels -/
noncomputable section
namespace ADM.Gowdy.VolumeRigid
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
  {A : Model E} (G : Factor A F)
open VolumeLocal VolumeLocalClosed VolumeMult VolumeBlock
open scoped BoundedContinuousFunction
open VolumeSaturation VolumeVelocity
variable {a b t : ℝ} {x : Kin E}

/-- The kernels of the positive energy at two distinct areas need not
vanish separately. Trivial intersection is sufficient. -/
def Separated (A : Model E) : Prop :=
  ∀ ⦃c d : ℝ⦄, c ≠ d → ∀ ⦃v : E⦄, A.C c v = 0 → A.C d v = 0 → v = 0

theorem leakage (hP : ∀ u, A.P u = 0) (hk : Separated A) (hab : a < b) (hx : x ≠ 0) :
    ∃ s ∈ Icc a b, VolumeMult.top G (frame G s x) ≠ frame G s x := by
  by_contra! hp
  obtain ⟨c,hac,hcb⟩ := exists_between hab
  obtain ⟨d,hcd,hdb⟩ := exists_between hcb
  let r := 4/3*(d-c)
  have hr : 0 < r := by dsimp [r]; linarith
  have hm : upper G x d = shift r (upper G x c) :=
    advected G hP hcd (fun t ht => hp t ⟨hac.le.trans ht.1,ht.2.trans hdb.le⟩)
  have hc := upper_annihilated G hp (show c ∈ Ioo a b from ⟨hac,hcb⟩)
  have hd := upper_annihilated G hp (show d ∈ Ioo a b from ⟨hac.trans hcd,hdb⟩)
  have hz : upper G x d = 0 := by
    apply Lp.ext
    have hs := History.shift_ae r (upper G x c)
    rw [← hm] at hs
    filter_upwards [hd,hs,(measurePreserving_sub_right volume r).quasiMeasurePreserving.ae hc,
      Lp.coeFn_zero E 2 (volume : Measure ℝ)] with u hu he ht hzero
    rw [hzero,Pi.zero_apply]
    apply hk (show u ≠ u-r by linarith) hu
    rw [he]
    exact ht
  have hne := (frame G d).injective.ne hx
  rw [map_zero] at hne
  exact read_ne G hne (hp d ⟨(hac.trans hcd).le,hdb.le⟩) hz

/-- A translated probability distribution at the fastest speed is impossible. -/
theorem strict_test (hP : ∀ u, A.P u = 0) (hk : Separated A) (hab : a < b) (hx : x ≠ 0) :
    ∃ u, ‖left u (frame G a x).val‖^2 <
      ‖left (u+4/3*(b-a)) (frame G b x).val‖^2 :=
  VolumeVelocity.upper_test G hab (leakage G hP hk hab hx)

theorem strict_upper (hP : ∀ u, A.P u = 0) (hk : Separated A) (hab : a < b) (hx : x ≠ 0) :
    (⟪x,increment G a b x⟫_ℂ).re < 4/3*(b-a) * ‖x‖^2 :=
  VolumeVelocity.increment_lt G hab (leakage G hP hk hab hx)

#print axioms leakage
#print axioms strict_test
#print axioms strict_upper

end ADM.Gowdy.VolumeRigid
