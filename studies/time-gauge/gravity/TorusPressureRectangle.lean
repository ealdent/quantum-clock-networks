import TorusPressureSwitch

/-! # A compact interpolation rectangle with six exact evaluations -/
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

def shearSlot (g : Fin 5) (d : State) : State := (0,hom g d.2.1,hom g d.2.2)
def waveSlot (j : Site) (d : State) : State := (0,siteAt j d.2.1,siteAt j d.2.2)
def move (g : Fin 5) (j : Site) (r t : ℝ) (d : State) : State :=
  (d.1,mask g j r t d.2.1,mask g j r t d.2.2)

variable (g : Fin 5) (j : Site) {r t : ℝ}

theorem move_mem (hr : Signal.band r) (ht : Signal.band t) (hd : d ∈ domain s a) :
    move g j r t d ∈ domain s a := by
  rw [domain_iff] at hd ⊢
  exact ⟨hd.1,mask_le g j hr ht hd.2.1,mask_le g j hr ht hd.2.2⟩

theorem move_eq (d : State) :
    move g j r t d = move g j 0 0 d + r • shearSlot g d + t • waveSlot j d := by
  simp only [move,shearSlot,waveSlot,mask,zero_smul,add_zero,Prod.mk_add_mk,
    Prod.smul_mk,smul_zero]

theorem data_change (ha : 0 < a) (m : ℝ) (z : Labels)
    (hr : r = 1 ∨ r = -1 ∨ r = 0) (ht : t = 1 ∨ t = -1 ∨ t = 0) :
    data b ρ ha m s (Signal.change g j r t z) = move g j r t (data b ρ ha m s z) := by
  rw [data,rawQ_change,rawP_change,switch_bound ha _ _ hr ht,switch_bound ha _ _ hr ht]
  rfl

#print axioms move_mem
#print axioms data_change

end ADM.Quantum.TorusAtlas.Clip.Pressure
