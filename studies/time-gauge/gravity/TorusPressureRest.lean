import TorusPressureNorm

/-! # The spectator contribution tends to the center in the compact norm -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.Pressure
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site idx)
open AntiWick.Infinite
open TensorForm (Index)
open LatticeAtlas (Sequence envelope loss lighter site)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1200000

variable {s c a : ℝ} {d : State} {u : Atlas s c}
variable (b : ScaleTT.Frame) (ρ : TorusQuantum.Width)

theorem center (s : ℝ) : weaken (s,0,0) = (s,0,0) := by
  simp only [weaken,both_apply,Prod.fst_zero,Prod.snd_zero,map_zero]
  rfl

def y (ha : 0 < a) (g : Fin 5) (j : Site) (s m : ℝ) (z : Labels) :=
  weaken (move g j 0 0 (data b ρ ha m s z))

theorem rest_limit (ha : 0 < a) (g : Fin 5) (j : Site) (z : Labels) :
    Tendsto (fun m => y b ρ ha g j s m z) (𝓝[>] 0) (𝓝 (s,0,0)) := by
  have firstStep : Continuous (fun m : ℝ => (m,Signal.change g j 0 0 z)) :=
    continuous_id.prodMk continuous_const
  have ct := (data_cont b ρ ha s).comp firstStep
  simp only [Function.comp_def] at ct
  have hz := ct.continuousWithinAt (x:=0) (s:=Set.Ioi 0)
  simp only [ContinuousWithinAt,data_zero,center] at hz
  simpa only [data_change b ρ g j ha _ _ (r:=0) (t:=0) (Or.inr (Or.inr rfl)) (Or.inr (Or.inr rfl)),y] using hz

theorem rectangle_eq (ha : 0 < a) (g : Fin 5) (j : Site) (m : ℝ) (z : Labels) (r t : ℝ) :
    weaken (move g j r t (data b ρ ha m s z)) =
      y b ρ ha g j s m z + r • h (s:=s) b ρ ha g m z + t • w (s:=s) b ρ ha j m z := by
  rw [move_eq,map_add,map_add,map_smul,map_smul]; rfl

#print axioms rest_limit
#print axioms rectangle_eq

end ADM.Quantum.TorusAtlas.Clip.Pressure
