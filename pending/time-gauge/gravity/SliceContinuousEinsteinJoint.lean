import SliceContinuousEinsteinMetric
import SliceContinuousEinsteinProjection

/-! # The full frame, including the normal derivative, varies smoothly on its moving domain -/
noncomputable section
namespace ADM.Slice.ContinuousMeter.EinsteinBand
open Filter Set Quantum
open scoped Topology ContDiff Matrix
open Quantum.TorusAtlas (Atlas Gauge Ball)
open Quantum.TorusAtlas.Clip (Window)
open Quantum.TorusModuli (Hom)
open Quantum.Osgood (staticState)
open Quantum.Osgood.Static (history)
open Quantum.TorusAtlas.Homogeneous (RegularAt path_regular)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1600000

variable {s c a r t : ℝ} {u : Atlas s c} {e : Hom}

open Lorentz (lengthSq locus)

private def timeAxis (_ : V) : V := (1,0)
private def strip (b : Gauge u) (a : ℝ) : Set (ℝ × Jet) :=
  {p | p.2 ∈ locus (familyMetric b p.1) (Einstein.events a) timeAxis}

private def upPair (b : Gauge u) (p : ℝ × Jet) :=
  Lorentz.up (familyMetric b p.1) p.2

private def normalPair (b : Gauge u) (p : ℝ × Jet) :=
  Lorentz.normal (familyMetric b p.1) timeAxis p.2

private theorem space_near {Y : Type} [TopologicalSpace Y] {p : Y}
    {A : Y → X →L[ℝ] Cov} (ha : ContinuousAt A p)
    (hq : ∀ x : X, x ≠ 0 → 0 < A p x x) :
    ∀ᶠ q in 𝓝 p, ∀ x : X, x ≠ 0 → 0 < A q x x := by
  have hc : ∀ᶠ q in 𝓝 p, ∀ x ∈ _root_.Metric.sphere (0:X) 1, 0 < A q x x := by
    apply (isCompact_sphere (0:X) 1).eventually_forall_of_forall_eventually
    intro x hx
    have hn : x ≠ 0 := by
      intro he
      simp [he] at hx
    have hf : ContinuousAt (fun r : Y × X => A r.1) (p,x) :=
      ContinuousAt.comp (f := Prod.fst) (g := A) ha continuousAt_fst
    have hs : ContinuousAt (fun r : Y × X => A r.1 r.2 r.2) (p,x) :=
      (hf.clm_apply continuousAt_snd).clm_apply continuousAt_snd
    exact hs.eventually (lt_mem_nhds (hq x hn))
  filter_upwards [hc] with q hq'
  intro x hx
  have hn := norm_pos_iff.mpr hx
  have hm : ‖x‖⁻¹ • x ∈ _root_.Metric.sphere (0:X) 1 := by
    rw [_root_.Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos
      (inv_pos.mpr hn),inv_mul_cancel₀ hn.ne']
  have h := hq' _ hm
  rw [map_smul,map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul,smul_eq_mul] at h
  exact pos_of_mul_pos_right (pos_of_mul_pos_right h (by positivity)) (by positivity)

private theorem joint (w : Window u a) (b : Gauge u) {p : ℝ × Jet}
    (hr : |p.1| < a) (hp : p ∈ strip b a) :
    strip b a ∈ 𝓝 p ∧ ContDiffAt ℝ ∞ (upPair b) p ∧
      ContDiffAt ℝ ∞ (normalPair b) p := by
  obtain ⟨ht,hq,hl⟩ := hp
  have hm : ContDiffAt ℝ ∞ (fun y : ℝ × Jet => familyMetric b y.1 y.2.1) p :=
    (smooth_metric w b (p:=(p.1,p.2.1)) hr (abs_lt.mpr ht)).comp p
      (f:=fun y : ℝ × Jet => (y.1,y.2.1)) (g:=fun q : ℝ × V => familyMetric b q.1 q.2)
      (contDiffAt_fst.prodMk contDiffAt_snd.fst)
  have hD : ContDiffAt ℝ ∞ (fun y : ℝ × Jet => y.2.2) p := contDiffAt_snd.snd
  have hi := induced_smooth (g:=familyMetric b) hm
  have hu : ContDiffAt ℝ ∞ (upPair b) p :=
    (Lorentz.invertible hq).contDiffAt_map_inverse.comp p hi
  have he : ContDiffAt ℝ ∞ (fun _ : ℝ × Jet => ((1,0):V)) p := contDiffAt_const
  have hs : ContDiffAt ℝ ∞ (fun y : ℝ × Jet => Lorentz.residual (familyMetric b y.1) y.2 (1,0)) p :=
    he.sub (hD.clm_apply (hu.clm_apply ((hm.clm_apply he).clm_comp hD)))
  have hf : ContDiffAt ℝ ∞ (fun y : ℝ × Jet => lengthSq (familyMetric b y.1) timeAxis y.2) p :=
    ((hm.clm_apply hs).clm_apply hs).neg
  refine ⟨?_,hu,((hf.sqrt hl.ne').inv (Real.sqrt_pos.mpr hl).ne').smul hs⟩
  have h₀ : ∀ᶠ y : ℝ × Jet in 𝓝 p, y.2.1 ∈ Einstein.events a :=
    continuousAt_snd.fst ((Einstein.events_open a).mem_nhds ht)
  filter_upwards [h₀,space_near hi.continuousAt hq,
    hf.continuousAt.eventually (lt_mem_nhds hl)] with y hy hs' hl'
  exact ⟨hy,hs',hl'⟩

private theorem normal_derivative (w : Window u a) (b : Gauge u) {p : ℝ × Jet}
    (hr : |p.1| < a) (hp : p ∈ strip b a) :
    ContDiffAt ℝ ∞ (fun y : ℝ × Jet =>
      fderiv ℝ (Lorentz.normal (familyMetric b y.1) timeAxis) y.2) p := by
  apply ContDiffAt.fderiv (f := fun y : ℝ × Jet => Lorentz.normal (familyMetric b y.1) timeAxis)
    (g:=Prod.snd) (n:=∞) _ contDiffAt_snd (by simp)
  exact (joint w b hr hp).2.2.comp (p,p.2) (contDiffAt_fst.fst.prodMk contDiffAt_snd)

private def drop (p : Label a × Jet) : ℝ × Jet := (p.1.val,p.2)

private theorem drop_cont : Continuous (drop (a:=a)) :=
  continuous_fst.subtype_val.prodMk continuous_snd

private theorem small (w : Window u a) (ξ : Label a) : |(ξ : ℝ)| < a := by
  rw [← shape_norm]; exact in_band w ξ

theorem joint_open (w : Window u a) (b : Gauge u) :
    IsOpen {p : Label a × Jet | p.2 ∈ (frames w b p.1).dom} := by
  rw [isOpen_iff_mem_nhds]
  intro p hp
  exact (drop_cont.continuousAt (x:=p)) ((joint w b (p:=drop p) (small w p.1) hp).1)

theorem family (w : Window u a) (b : Gauge u) : SmoothFamily (frames w b) := by
  refine ⟨common_patch_open (joint_open w b),?_,?_⟩
  · intro p hp
    exact ((joint w b (p:=drop p) (small w p.1) (hp.2 p.1)).2.2.continuousAt.comp
      (x:=p) drop_cont.continuousAt).continuousWithinAt
  · intro p hp
    exact ((normal_derivative w b (p:=drop p) (small w p.1) (hp.2 p.1)).continuousAt.comp
      (x:=p) drop_cont.continuousAt).continuousWithinAt

theorem up_continuous (w : Window u a) (b : Gauge u) :
    ContinuousOn (fun p : Label a × Jet => (frames w b p.1).up p.2)
      {p | p.2 ∈ (frames w b p.1).dom} := by
  intro p hp
  exact ((joint w b (p:=drop p) (small w p.1) hp).2.1.continuousAt.comp
    (x:=p) drop_cont.continuousAt).continuousWithinAt

theorem metric_continuous (w : Window u a) (b : Gauge u) :
    ContinuousOn (fun p : Label a × V => (frames w b p.1).g p.2)
      (univ ×ˢ Einstein.events a) := by
  intro p hp
  exact ((smooth_metric w b (p:=(p.1,p.2)) (small w p.1) (abs_lt.mpr hp.2)).continuousAt.comp
    (x:=p) (continuous_fst.subtype_val.prodMk continuous_snd).continuousAt).continuousWithinAt

#print axioms joint_open
#print axioms family
#print axioms up_continuous
#print axioms metric_continuous
end ADM.Slice.ContinuousMeter.EinsteinBand
