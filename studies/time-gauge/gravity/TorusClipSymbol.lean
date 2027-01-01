import TorusClipContinuous

/-! # The full reduced Hamiltonian evaluated on a smooth saturated extension -/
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

variable (ha : Window u a)

def symbol (ha : Window u a) (m r : ℝ) (z : Labels) :=
  u.H (data b ρ ha.pos m r z)

theorem symbol_eq (m r : ℝ) (z : Labels) :
    symbol b ρ ha m r z = u.hw (weaken (data b ρ ha.pos m r z)) := rfl

theorem Window.cont (ha : Window u a) : ContinuousOn u.hw (compactSet s a) :=
  fun _ hy => (ha.analytic _ hy).continuousAt.continuousWithinAt

theorem Window.bounded (ha : Window u a) :
    ∃ C : ℝ, ∀ y ∈ domain s a, |u.H y| ≤ C := by
  obtain ⟨C,hC⟩ := (compact s a).exists_bound_of_continuousOn ha.cont
  exact ⟨C,fun _ hy => by simpa only [Real.norm_eq_abs] using hC _ (mem_compactSet hy)⟩

theorem symbol_cont {r : ℝ} (hr : |r-s| ≤ a) :
    Continuous (fun y : ℝ × Labels => symbol b ρ ha y.1 r y.2) :=
  ha.cont.comp_continuous (data_cont b ρ ha.pos r)
    fun _ => mem_compactSet (data_mem b ρ ha.pos hr _ _)

theorem symbol_measurable {r : ℝ} (hr : |r-s| ≤ a) (m : ℝ) :
    Measurable (symbol b ρ ha m r) := by
  letI := AntiWick.Infinite.allMode_countable
  exact ((symbol_cont b ρ ha hr).comp (continuous_const.prodMk continuous_id)).measurable

#print axioms Window.bounded
#print axioms symbol_cont
#print axioms symbol_measurable

end ADM.Quantum.TorusAtlas.Clip
