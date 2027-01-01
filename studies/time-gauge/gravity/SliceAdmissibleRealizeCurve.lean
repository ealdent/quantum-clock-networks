import SliceAdmissibleRealizePair
import SliceContinuousEinsteinDirection
import SliceAdmissibleTorusClass

/-! # An ambient smooth extension of the exact Einstein shape band -/
noncomputable section
namespace ADM.Slice.LocalAction.Realize

open Filter Set Pair MeasureTheory Direct
open ContinuousMeter (Readout Admissible Along SmoothFamily)
open ContinuousMeter.Realization.Integral
open Sample.Binary (site)
open Endpoint.TwoSite (Pulses probe periodic)
open scoped Topology ContDiff Classical
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1600000

namespace Shape
open ContinuousMeter.EinsteinBand (shape shape_norm familyMetric smooth_metric induced_smooth)
open Quantum.TorusAtlas (Atlas Gauge)
open Quantum.TorusAtlas.Clip (Window)
open Quantum.TorusAtlas.Homogeneous (RegularAt path_regular)
open Quantum.Osgood.Static (history)
open ContinuousMeter
variable {s c a r t : ℝ} {u : Atlas s c}

/-- The strictly positive forms on the fixed spatial tangent space form
an open set, without any choice of eigenvectors. -/
theorem positive_open : IsOpen {L : X →L[ℝ] Cov | ∀ x, x ≠ 0 → 0 < L x x} := by
  rw [isOpen_iff_mem_nhds]
  intro L hL
  have hu : ∀ᶠ K in 𝓝 L, ∀ x ∈ _root_.Metric.sphere (0:X) 1, 0 < K x x := by
    apply (isCompact_sphere (0:X) 1).eventually_forall_of_forall_eventually
    intro x hx
    have h : Continuous (fun y : (X →L[ℝ] Cov) × X => y.1 y.2 y.2) := by fun_prop
    exact h.continuousAt.eventually (lt_mem_nhds (hL x (by rintro rfl; simp at hx)))
  filter_upwards [hu] with K hk
  intro x hx
  have h := norm_pos_iff.mpr hx
  have he : ‖x‖⁻¹ • x ∈ _root_.Metric.sphere (0:X) 1 := by
    rw [_root_.Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr h),inv_mul_cancel₀ h.ne']
  have H := hk _ he
  rw [map_smul,map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul,smul_eq_mul] at H
  exact pos_of_mul_pos_right (pos_of_mul_pos_right H (by positivity)) (by positivity)

private theorem regular_at (w : Window u a) (b : Gauge u) (hr : |r| < a) :
    ∀ t ∈ Ioo (-a) a, RegularAt b (history s (shape r)) t :=
  fun t ht => path_regular b (Quantum.Osgood.Static.solution w
    (e:=shape r) (by rwa [shape_norm] : ‖shape r‖ < a).le t ht).1
    (Quantum.Osgood.Static.smooth _ _).contDiffAt

/-- We need a smooth normal on an open joint patch in ℝ × Jet, including
at the two endpoints of the measured interval. Outside the open strip
of regular histories the jet patch is empty. -/
def curve (w : Window u a) (b : Gauge u) (r : ℝ) : Frame :=
  if hr : |r| < a then Einstein.frame b (history s (shape r)) a (regular_at w b hr)
  else Lorentz.frame 0 ∅ (1,0) isOpen_empty (fun _ h => False.elim h) (by simp)

theorem curve_band (w : Window u a) (b : Gauge u) (ξ : EinsteinBand.Label a) :
    curve w b ξ.val = EinsteinBand.frames w b ξ := by
  have hi := EinsteinBand.in_band w ξ
  rw [shape_norm] at hi
  rw [curve,dif_pos hi]
  rfl

private def axis (_ : V) : V := (1,0)

private theorem curve_iff (w : Window u a) (b : Gauge u) (p : ℝ × Jet) :
    p ∈ Family.joint (curve w b) ↔ |p.1| < a ∧
      p.2 ∈ Lorentz.locus (familyMetric b p.1) (Einstein.events a) axis := by
  change p.2 ∈ (curve w b p.1).dom ↔ _
  by_cases hr : |p.1| < a
  · rw [curve,dif_pos hr,and_iff_right hr]
    rfl
  rw [curve,dif_neg hr]
  change p.2.1 ∈ (∅ : Set V) ∧ _ ↔ _
  simp [hr]

private theorem curve_local (w : Window u a) (b : Gauge u) {p : ℝ × Jet}
    (hp : p ∈ Family.joint (curve w b)) :
    Family.joint (curve w b) ∈ 𝓝 p ∧
      ContDiffAt ℝ ∞ (fun y : ℝ × Jet => (curve w b y.1).n y.2) p := by
  obtain ⟨hr,ht,hq,hl⟩ := (curve_iff w b p).mp hp
  have hr' : ∀ᶠ y : ℝ × Jet in 𝓝 p, |y.1| < a :=
    continuousAt_fst.abs.eventually (gt_mem_nhds hr)
  have hm : ContDiffAt ℝ ∞ (fun y : ℝ × Jet => familyMetric b y.1 y.2.1) p :=
    (smooth_metric w b (p:=(p.1,p.2.1)) hr (abs_lt.mpr ht)).comp p
      (f:=fun y : ℝ × Jet => (y.1,y.2.1)) (g:=fun q : ℝ × V => familyMetric b q.1 q.2)
      (contDiffAt_fst.prodMk contDiffAt_snd.fst)
  have hi := induced_smooth (g:=familyMetric b) hm
  have hd : ContDiffAt ℝ ∞ (fun y : ℝ × Jet => y.2.2) p := contDiffAt_snd.snd
  have hu : ContDiffAt ℝ ∞ (fun y : ℝ × Jet => Lorentz.up (familyMetric b y.1) y.2) p :=
    (Lorentz.invertible hq).contDiffAt_map_inverse.comp p hi
  have he : ContDiffAt ℝ ∞ (fun _ : ℝ × Jet => ((1,0):V)) p := contDiffAt_const
  have hs : ContDiffAt ℝ ∞ (fun y : ℝ × Jet => Lorentz.residual (familyMetric b y.1) y.2 (1,0)) p :=
    he.sub (hd.clm_apply (hu.clm_apply ((hm.clm_apply he).clm_comp hd)))
  have hf : ContDiffAt ℝ ∞ (fun y : ℝ × Jet => Lorentz.lengthSq (familyMetric b y.1) axis y.2) p :=
    ((hm.clm_apply hs).clm_apply hs).neg
  constructor
  · have ht' : ∀ᶠ y : ℝ × Jet in 𝓝 p, y.2.1 ∈ Einstein.events a :=
      continuousAt_snd.fst ((Einstein.events_open a).mem_nhds ht)
    filter_upwards [hr',ht',hi.continuousAt.eventually (positive_open.eventually_mem hq),
      hf.continuousAt.eventually (lt_mem_nhds hl)] with y hyr hyt hyq hyl
    exact (curve_iff w b y).mpr ⟨hyr,hyt,hyq,hyl⟩
  · refine (((hf.sqrt hl.ne').inv (Real.sqrt_pos.mpr hl).ne').smul hs).congr_of_eventuallyEq ?_
    filter_upwards [hr'] with y hyr
    rw [curve,dif_pos hyr]
    rfl

theorem curve_open (w : Window u a) (b : Gauge u) :
    IsOpen (Family.joint (curve w b)) :=
  isOpen_iff_mem_nhds.mpr fun _ hp => (curve_local w b hp).1

theorem curve_smooth (w : Window u a) (b : Gauge u) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Jet => (curve w b p.1).n p.2) (Family.joint (curve w b)) :=
  fun _ hp => (curve_local w b hp).2.contDiffWithinAt

#print axioms positive_open
#print axioms curve_band
#print axioms curve_open
#print axioms curve_smooth

end Shape
end ADM.Slice.LocalAction.Realize
