import TorusOsgoodPropagation
import TorusClipFlow

/-! # The reduced Einstein Hamiltonian and its finite sections as real detectors -/
noncomputable section
namespace ADM.Quantum.Osgood
open Filter Set MeasureTheory
open scoped Topology
open Real (log exp)
variable {D C T A x y : ℝ}

open AntiWick (Fock)
open AntiWick.Infinite (analyze law resolution_sq operator operator_sub operator_norm
  operator_selfAdjoint operator_const diagonal diagonal_integrable operator_square)
open scoped InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 2800
set_option maxHeartbeats 1200000
variable {κ : Type} [DecidableEq κ]

open AntiWick (Invariant)
open AntiWick.Infinite (AllMode neutral physical component)

open AntiWick.Infinite (embed End)
open LatticeCharge (Site)
open TorusQuantum (Mode)
variable {A₀ B₀ P₀ : Detector} {h a b c : ℝ}

open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window time time_mem continuum rate)
variable {s : ℝ} {u : Atlas s c}


def Detector.scale (k : ℝ) (F : Detector) : Detector where
  value z := k * F.value z
  cap := |k| * F.cap
  measurable := measurable_const.mul F.measurable
  bounded z := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (F.bounded z) (abs_nonneg k)
  invariant i t z := congrArg (k * ·) (F.invariant i t z)

theorem Detector.scale_act (k : ℝ) (F : Detector) : (F.scale k).act = (k:ℂ) • F.act := by
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_left ℂ
  intro x
  change ⟪x.val, (F.scale k).op y.val⟫_ℂ = ⟪x.val, (k:ℂ) • F.op y.val⟫_ℂ
  unfold Probe.op
  rw [inner_smul_right,AntiWick.Infinite.operator_inner,AntiWick.Infinite.operator_inner,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  simp only [scale,Complex.ofReal_mul]
  ring

theorem TimeContinuous.scale {F : ℝ → Detector} (hF : TimeContinuous F) (k : ℝ) :
    TimeContinuous (fun t => (F t).scale k) := by
  intro t ε he
  have hq : 0 < 1 + |k| := by positivity
  filter_upwards [hF t (ε/(1+|k|)) (div_pos he hq)] with r hr z
  change |k * (F r).value z - k * (F t).value z| < ε
  rw [← mul_sub,abs_mul]
  exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (abs_nonneg _)).trans_lt
    ((lt_div_iff₀' hq).mp (hr z))

variable (frame : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)

def clipEnergy (w : Window u a) (t : ℝ) : Detector where
  value := TorusAtlas.Clip.symbol frame ρ w frame.unit (time s a (s+t))
  cap := w.major
  bounded := TorusAtlas.Clip.global_bound frame ρ w (time_mem w.pos s (s+t)) frame.unit
  measurable := TorusAtlas.Clip.symbol_measurable frame ρ w (time_mem w.pos s (s+t)) frame.unit
  invariant := TorusAtlas.Clip.invariant frame ρ w (time_mem w.pos s (s+t))

def clipFinite (w : Window u a) (S : Finset Site) (t : ℝ) : Detector where
  value := TorusAtlas.Clip.part frame ρ w S frame.unit (time s a (s+t))
  cap := w.major
  bounded := TorusAtlas.Clip.section_bound frame ρ w (time_mem w.pos s (s+t)) S frame.unit
  measurable := TorusAtlas.Clip.section_measurable frame ρ w (time_mem w.pos s (s+t)) S frame.unit
  invariant := TorusAtlas.Clip.section_invariant frame ρ w (time_mem w.pos s (s+t)) S

def clockK (w : Window u a) (t : ℝ) := (clipEnergy frame ρ w t).scale (-4/c)
def clockPart (w : Window u a) (S : Finset Site) (t : ℝ) := (clipFinite frame ρ w S t).scale (-4/c)

theorem clip_regular : TimeContinuous (clipEnergy frame ρ w) := by
  intro t ε he
  obtain ⟨δ,hδ,hq⟩ := w.modulus he
  have h : Continuous (fun x => time s a (s+x)) :=
    (TorusAtlas.Clip.time_cont s a).comp (continuous_const.add continuous_id)
  filter_upwards [h.continuousAt.eventually (Metric.ball_mem_nhds (time s a (s+t)) hδ)] with r hr z
  exact hq _ _ (time_mem w.pos s (s+r)) (time_mem w.pos s (s+t)) hr _ _
    (TorusAtlas.Clip.norm_bound w.pos (TorusAtlas.Clip.rawQ frame ρ frame.unit z))
    (TorusAtlas.Clip.norm_bound w.pos (TorusAtlas.Clip.rawP frame ρ frame.unit z))

theorem clock_regular : TimeContinuous (clockK frame ρ w) := (clip_regular frame ρ w).scale _

theorem clock_limit (t : ℝ) {S : ℕ → Finset Site} (hs : Tendsto S atTop atTop) :
    BoundedLimit (fun n => clockPart frame ρ w (S n) t) (clockK frame ρ w t) := by
  constructor
  · refine ⟨|-4/c| * w.major + |-4/c| * w.major,Eventually.of_forall fun n => ?_⟩
    exact ae_of_all _ fun z => (abs_sub _ _).trans
      (add_le_add ((clockPart frame ρ w (S n) t).bounded z) ((clockK frame ρ w t).bounded z))
  · exact ae_of_all _ fun z =>
      ((TorusAtlas.Clip.section_point frame ρ w (time_mem w.pos s (s+t)) frame.unit z).comp hs).const_mul _

#print axioms Detector.scale_act
#print axioms clock_regular
#print axioms clock_limit
end ADM.Quantum.Osgood
