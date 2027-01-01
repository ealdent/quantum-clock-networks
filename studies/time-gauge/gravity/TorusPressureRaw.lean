import TorusPressureSelect

/-! # Action of sign changes and the zero stencil before clipping -/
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

variable (g : Fin 5) (j : Site) (m r t : ℝ) (z : Labels)

def switch (x : Slots) : Slots :=
  (fun i => if i = g then r * x.1 i else x.1 i,
   fun i => if i = j then t • x.2 i else x.2 i)

theorem rawQ_change :
    rawQ b ρ m (Signal.change g j r t z) = switch g j r t (rawQ b ρ m z) := by
  apply Prod.ext
  · funext i
    by_cases h : i = g <;> simp [rawQ,Signal.change,switch,h]
    ring
  · funext i k
    by_cases h : i = j <;>
      simp [rawQ,sumLabel,diffLabel,Signal.change,switch,h]
    split <;> ring

theorem rawP_change :
    rawP b ρ m (Signal.change g j r t z) = switch g j r t (rawP b ρ m z) := by
  apply Prod.ext
  · funext i
    by_cases h : i = g <;> simp [rawP,Signal.change,switch,h]
    ring
  · funext i k
    by_cases h : i = j <;>
      simp [rawP,sumLabel,diffLabel,Signal.change,switch,h]
    split <;> ring

#print axioms rawQ_change
#print axioms rawP_change

end ADM.Quantum.TorusAtlas.Clip.Pressure
