import TorusPressurePlane

/-! # The selected wave displacement in the compact norm -/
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

theorem wave_eq (ha : 0 < a) (j : Site) (m : ℝ) (z : Labels) :
    w (s:=s) b ρ ha j m z = m •
      ((wf a j (rawQ b ρ m z) * (sumLabel z j).re) • Signal.waveQ b j 0 +
       (wf a j (rawQ b ρ m z) * (diffLabel z j).im) • Signal.waveQ b j 1 +
       (wf a j (rawP b ρ m z) * (sumLabel z j).im) • Signal.waveP b j 0 +
       (wf a j (rawP b ρ m z) * -(diffLabel z j).re) • Signal.waveP b j 1) := by
  simp only [w,Signal.waveQ,Signal.waveP,← map_smul,← map_add]
  simp only [waveSlot,data,waveQ_eq,waveP_eq,Prod.smul_mk,Prod.mk_add_mk,
    smul_zero,zero_add,add_zero]

#print axioms wave_eq

end ADM.Quantum.TorusAtlas.Clip.Pressure
