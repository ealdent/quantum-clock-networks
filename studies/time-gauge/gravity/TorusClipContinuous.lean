import TorusClipTopology
import TorusClipLabels

/-! # Norm continuity from the unrestricted product of all phase planes -/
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

theorem rawQ_cont : Continuous (fun y : ℝ × Labels => rawQ b ρ y.1 y.2) := by
  apply Continuous.prodMk
  · exact continuous_pi fun i => by fun_prop
  · refine continuous_pi fun i => continuous_pi fun j => ?_
    simp only [sumLabel,diffLabel]
    split <;> fun_prop

theorem rawP_cont : Continuous (fun y : ℝ × Labels => rawP b ρ y.1 y.2) := by
  apply Continuous.prodMk
  · exact continuous_pi fun i => by fun_prop
  · refine continuous_pi fun i => continuous_pi fun j => ?_
    simp only [sumLabel,diffLabel]
    split <;> fun_prop

def check (ha : 0 < a) (v : Slots) : Checked :=
  ((bound ha v).1,fun i => (bound ha v).2 i / loss i)

theorem check_cont (ha : 0 < a) : Continuous (check ha) := by
  refine Continuous.prodMk (continuous_pi fun i => ?_) (continuous_pi fun i => ?_)
  · exact (single_cont a).comp ((continuous_apply i).comp continuous_fst)
  · exact ((continuous_apply i.2.2).comp
      ((pair_cont a).comp ((continuous_apply (site i)).comp continuous_snd))).div_const _

theorem data_cont (ha : 0 < a) (r : ℝ) :
    Continuous (fun y : ℝ × Labels => weaken (data b ρ ha y.1 r y.2)) := by
  refine norm_continuous (s:=r) (a:=a)
    (fun _ => mem_compactSet (data_mem b ρ ha (by rw [sub_self,abs_zero]; exact ha.le) _ _)) ?_
  exact continuous_const.prodMk (((check_cont ha).comp (rawQ_cont b ρ)).prodMk
    ((check_cont ha).comp (rawP_cont b ρ)))

#print axioms rawQ_cont
#print axioms data_cont

end ADM.Quantum.TorusAtlas.Clip
