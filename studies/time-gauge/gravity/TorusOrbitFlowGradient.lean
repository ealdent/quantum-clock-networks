import TorusOrbitFlowJoint

/-! # Joint continuity of the actual continuum Einstein Poisson bracket -/
noncomputable section
namespace ADM.Quantum.Osgood
open Filter Set MeasureTheory
open scoped Topology Uniformity InnerProductSpace ComplexConjugate
open AntiWick (Fock Invariant turn)
open AntiWick.Infinite (AllMode neutral component End)
open AntiWick.Infinite.Packet (Labels Localized Initialized)
open TorusAtlas (Atlas Ball Coord)
open TorusAtlas.Clip (Window)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1100000
variable {F G U : ℝ → Detector} {T D C a s c : ℝ}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {u : Atlas s c}
  {w : Window u a} {α : ℝ → Labels} {ψ : ℝ → ↥neutral}

open AntiWick.Infinite
open LatticeCharge (Site)
open TorusQuantum (Mode)
open TorusAtlas.Clip (time time_mem rawQ_cont rawP_cont check_cont)
variable {R : Finset Site} {B : Detector} {H : Probe (Mode R)} {frame : ScaleTT.Frame}


theorem fullPoint_joint (frame : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a) :
    Continuous (fun y : ℝ × Labels => fullPoint frame ρ w y.1 y.2) := by
  have hu : Continuous (fun y : ℝ × Labels => (frame.unit,y.2)) :=
    continuous_const.prodMk continuous_snd
  have he : Continuous (fun y : ℝ × Labels => time s a (s+y.1)) :=
    (TorusAtlas.Clip.time_cont s a).comp ((continuous_const (y:=s)).add continuous_fst)
  have hv := ((TorusAtlas.Clip.data_cont frame ρ w.pos s).comp hu).snd
  exact he.prodMk hv

theorem lowGradient_joint (frame : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (w : Window u a) (i : Mode R) :
    Continuous (fun y : ℝ × Labels =>
      lowGradient frame ρ w i (y.2 ∘ embed R) (fullPoint frame ρ w y.1 y.2)) := by
  obtain ⟨M,hc⟩ := sample_cap frame ρ w.pos R
  have ht := hc.comp (JetCap.dilate _ frame.positive.le)
  have hv : Continuous (variation frame ρ a R) :=
    ht.contDiff.continuous_fderiv (by norm_num)
  have hx : Continuous (fun y : ℝ × Labels => (y.2 ∘ embed R)) :=
    continuous_pi fun k => (continuous_apply (embed R k)).comp continuous_snd
  have he : Continuous (fun y : ℝ × Labels =>
      fderiv ℝ (einstein u) (fullPoint frame ρ w y.1 y.2)) := by
    refine continuous_iff_continuousAt.mpr fun y => ?_
    exact (((einstein_smooth w (fullPoint_mem frame ρ w y.1 y.2)).fderiv_right
      (m:=1) (by norm_num)).continuousAt).comp (f:=fun y : ℝ × Labels => fullPoint frame ρ w y.1 y.2)
        (fullPoint_joint frame ρ w).continuousAt
  exact (selector i).continuous.comp (he.clm_comp (hv.comp hx))

theorem fullBracket_joint (frame : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (w : Window u a) (hg : BddTwo H) :
    Continuous (fun y : ℝ × Labels => fullBracket frame ρ w y.1 hg y.2) := by
  have hx : Continuous (fun y : ℝ × Labels => (y.2 ∘ embed R)) :=
    continuous_pi fun k => (continuous_apply (embed R k)).comp continuous_snd
  unfold fullBracket contraction
  refine continuous_const.mul (Complex.continuous_im.comp ?_)
  exact continuous_finset_sum _ (fun i _ =>
    (continuous_star.comp (lowGradient_joint frame ρ w i)).mul
      (((selector i).continuous.comp hg.one.cont).comp hx))

theorem Detector.Lifts.continuous (hl : B.Lifts (embed R) H) (hg : BddTwo H) :
    Continuous B.value := by
  have hp : Continuous (fun y : Labels => y ∘ embed R) := continuous_pi fun i =>
    continuous_apply (embed R i)
  rw [show B.value = H.value ∘ (fun y => y ∘ embed R) from funext hl]
  exact (Complex.continuous_re.comp hg.smooth.continuous).comp hp

def classicalRate (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (hg : BddTwo H) (hl : B.Lifts (embed R) H) (t : ℝ) : Detector :=
  clockBracket (unitFrame β) ρ w t hg hl

theorem classicalRate_bound (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (hg : BddTwo H) (hl : B.Lifts (embed R) H) :
    ∃ M : ℝ, ∀ t z, |(classicalRate β ρ w hg hl t).value z| ≤ M :=
  ⟨(contraction_cap (unitFrame β) ρ w hg).choose,
    fun t z => (classicalRate β ρ w hg hl t).bounded z⟩

#print axioms fullBracket_joint
#print axioms classicalRate_bound
end ADM.Quantum.Osgood
