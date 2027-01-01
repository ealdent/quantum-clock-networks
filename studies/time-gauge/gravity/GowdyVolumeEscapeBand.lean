import GowdyVolumeEscapeRectangle

/-! # A residence bound from the current of the momentum-weighted packet -/
noncomputable section
namespace ADM.Gowdy.VolumeEscape
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open History MeasureTheory Set VolumeFlow VolumeProp VolumeTrace
open ArealFourier (fourier)
open scoped InnerProductSpace ENNReal
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {x z w : Kin E} {R c : ℝ} {a b l r t D : ℝ}
open VolumeCurrent
variable (A : Model E)

/-- A cumulative probability in geometric log volume, with data at log area zero. -/
def below (x : Kin E) (t c : ℝ) : ℝ := ‖left c (slice A t x)‖^2

theorem below_nonneg (x : Kin E) (t c : ℝ) : 0 ≤ below A x t c := sq_nonneg _

theorem below_add (x : Kin E) (t c : ℝ) :
    below A x t c + ‖right c (slice A t x)‖^2 = ‖x‖^2 := by
  rw [below,VolumeFlow.partition,LinearIsometryEquiv.norm_map]

theorem below_le (x : Kin E) (t c : ℝ) : below A x t c ≤ ‖x‖^2 :=
  (le_add_of_nonneg_right (sq_nonneg _)).trans (below_add A x t c).le

theorem below_antitone (x : Kin E) (c : ℝ) (hab : a ≤ b) :
    below A x b c ≤ below A x a c := slice_cone A hab (by linarith) x

theorem below_integral (hx : Band R x) (t l r : ℝ) :
    (∫ q in l..r, ‖T R q ((history A).U 0 t x)‖^2) =
      below A x t r - below A x t l := by
  have hb := band_preserved A 0 t hx
  have hi := T_integrable_sq hb
  unfold below left
  rw [slice_apply,VolumeTrace.probability measurableSet_Iic hb,
    VolumeTrace.probability measurableSet_Iic hb,
    intervalIntegral.integral_Iic_sub_Iic hi.integrableOn hi.integrableOn]

def Floor (a b D : ℝ) : Prop :=
  ∀ t ∈ Icc a b, ∀ y : E, D * ‖y‖^2 ≤ (⟪y,A.C t y⟫_ℂ).re

theorem row (hD : 0 ≤ D) (hc : Floor A a b D) (ht : t ∈ Icc a b)
    (hlr : l ≤ r) (hx : Band R x) (w : Kin E) :
    D * (below A x b r - below A x a l) ≤ ∫ q in l..r, VolumeCurrent.flux A R w x 0 t q := by
  have hd := sub_le_sub (below_antitone A x r ht.2) (below_antitone A x l ht.1)
  refine (mul_le_mul_of_nonneg_left hd hD).trans ?_
  rw [← below_integral A hx, ← intervalIntegral.integral_const_mul]
  have hj : Continuous (fun q => VolumeCurrent.flux A R w x 0 t q) := by
    have h := (flux_joint A R w x 0).comp ((continuous_const (y := t)).prodMk continuous_id)
    exact h
  have hk := (T_continuous R ((history A).U 0 t x)).norm.pow 2
  refine intervalIntegral.integral_mono_on hlr ((continuous_const.mul hk).intervalIntegrable _ _)
    (hj.intervalIntegrable _ _) ?_
  intro q _
  unfold VolumeCurrent.flux current
  exact (hc t ht _).trans (le_add_of_nonneg_left (by positivity))

theorem residence (hab : a ≤ b) (hlr : l ≤ r) (hD : 0 ≤ D) (hc : Floor A a b D)
    (hR : 0 ≤ R) (hx : Band R x) (hw : TimesK x w) (hb : Band R w) :
    (b-a) * (D * (below A x b r - below A x a l)) ≤ (r-l) * ‖w‖^2 :=
  rectangle (F := VolumeCurrent.flux A R w x 0) (flux_joint A R w x 0) hab hlr
    (fun _ ht => row A hD hc ht hlr hx w)
    (fun c _ => flux_le A 0 a b c hR hw hb hx)

theorem band_residence (hab : a ≤ b) (hlr : l ≤ r) (hD : 0 ≤ D) (hc : Floor A a b D)
    (hR : 0 ≤ R) (hx : Band R x) :
    (b-a) * (D * (below A x b r - below A x a l)) ≤ (r-l) * (R * ‖x‖)^2 := by
  obtain ⟨w, hw, hb, hn⟩ := multiply hR hx
  exact (residence A hab hlr hD hc hR hx hw hb).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hn 2) (sub_nonneg.mpr hlr))

#print axioms below
#print axioms below_nonneg
#print axioms below_add
#print axioms below_le
#print axioms below_antitone
#print axioms below_integral
#print axioms Floor
#print axioms row
#print axioms residence
#print axioms band_residence

end ADM.Gowdy.VolumeEscape
