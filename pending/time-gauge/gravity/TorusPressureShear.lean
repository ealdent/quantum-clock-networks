import TorusPressureRectangle

/-! # The homogeneous displacement is a contractively rescaled shear pair -/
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

def hf (a : ℝ) (g : Fin 5) (x : Slots) := factor ((x.1 g)^2/a^2)
def wf (a : ℝ) (j : Site) (x : Slots) := factor (sqLength (x.2 j)/a^2)

def h {s : ℝ} (ha : 0 < a) (g : Fin 5) (m : ℝ) (z : Labels) :=
  weaken (shearSlot g (data b ρ ha m s z))

def w {s : ℝ} (ha : 0 < a) (j : Site) (m : ℝ) (z : Labels) :=
  weaken (waveSlot j (data b ρ ha m s z))

theorem shear_eq (ha : 0 < a) (g : Fin 5) (m : ℝ) (z : Labels) :
    h (s:=s) b ρ ha g m z = m •
      ((hf a g (rawQ b ρ m z) * (Signal.shear g z).re) • Signal.shearQ ρ g +
       (hf a g (rawP b ρ m z) * (Signal.shear g z).im) • Signal.shearP ρ g) := by
  simp only [h,Signal.shearQ,Signal.shearP,← map_smul,← map_add]
  congr 1
  simp only [shearSlot,hom,data,bound_hom,single,radial,Signal.shear,
    Prod.smul_mk,Prod.mk_add_mk,smul_zero,zero_add,add_zero,hf,smul_smul]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · change _ • shearUnit g = _ • shearUnit g
    congr 1
    simp only [rawQ]
    ring
  · change _ • shearUnit g = _ • shearUnit g
    congr 1
    simp only [rawP]
    ring

#print axioms shear_eq

end ADM.Quantum.TorusAtlas.Clip.Pressure
