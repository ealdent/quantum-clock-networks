import TorusClipSection

/-! # Measurability and a common bound including every cylinder section -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site)
open TensorForm (Index)
open LatticeAtlas (Sequence envelope loss lighter site)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1200000

variable {s c a : ℝ} {d : State} {u : Atlas s c}
variable (b : ScaleTT.Frame) (ρ : TorusQuantum.Width)

theorem commute (S : Finset Site) (y : State) : weaken (cutoff S y) = cutoff S (weaken y) := by
  have h (x : Sequence) : lighter (keep S x) = keep S (lighter x) := by
    ext i
    simp only [LatticeAtlas.lighter_apply,keep_apply]
    split <;> simp
  simp only [cutoff_apply,weaken_apply,h]

variable (ha : Window u a) {r : ℝ}

theorem section_cont (hr : |r-s| ≤ a) (S : Finset Site) :
    Continuous (fun y : ℝ × Labels => part b ρ ha S y.1 r y.2) := by
  have hm (y : ℝ × Labels) : cutoff S (weaken (data b ρ ha.pos y.1 r y.2)) ∈ compactSet s a := by
    rw [← commute]
    exact mem_compactSet (cutoff_mem S (data_mem b ρ ha.pos hr _ _))
  have h := ha.cont.comp_continuous
    ((cutoff S).continuous.comp (data_cont b ρ ha.pos r)) hm
  simpa only [part,Atlas.H,commute,Function.comp_def] using h

theorem section_measurable (hr : |r-s| ≤ a) (S : Finset Site) (m : ℝ) :
    Measurable (part b ρ ha S m r) := by
  letI := AntiWick.Infinite.allMode_countable
  exact ((section_cont b ρ ha hr S).comp
    (continuous_const.prodMk continuous_id)).measurable

#print axioms section_cont
#print axioms section_measurable

end ADM.Quantum.TorusAtlas.Clip
