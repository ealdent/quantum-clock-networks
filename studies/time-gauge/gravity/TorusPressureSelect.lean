import TorusClipOperator
import TorusSignalDirections

/-! # Extract the physical contributions of a selected shear and one wave site -/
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

def hom (g : Fin 5) (x : Coord) := x.1 g • shearUnit g

def toneAt (j : Site) (k : Fin 2) (x : Coord) :=
  (envelope (idx j k) * x.2 (idx j k)) • wave j k

def siteAt (j : Site) (x : Coord) := toneAt j 0 x + toneAt j 1 x

theorem hom_eval (g : Fin 5) (x : Coord) (i : Fin 5) :
    (hom g x).1 i = if i = g then x.1 i else 0 := by
  by_cases h : i = g <;> simp [hom,shearUnit,h]

theorem hom_wave (g : Fin 5) (x : Coord) : (hom g x).2 = 0 := by
  simp [hom,shearUnit]

theorem site_hom (j : Site) (x : Coord) : (siteAt j x).1 = 0 := by
  simp [siteAt,toneAt,wave]

theorem tone_eval (j : Site) (k : Fin 2) (x : Coord) (i : Index) :
    (toneAt j k x).2 i = if i = idx j k then x.2 i else 0 := by
  simp only [toneAt,wave,Prod.smul_snd,BoundedContinuousFunction.smul_apply,
    smul_eq_mul,tone_apply]
  by_cases h : i = idx j k
  · subst i
    rw [if_pos rfl, mul_comm _ (x.2 _), mul_assoc,
      mul_inv_cancel₀ (LatticeAtlas.envelope_pos _).ne',mul_one,if_pos rfl]
  · rw [if_neg h,mul_zero,if_neg h]

theorem site_eval (j : Site) (x : Coord) (i : Index) :
    (siteAt j x).2 i = if site i = j then x.2 i else 0 := by
  rw [siteAt,Prod.snd_add,BoundedContinuousFunction.add_apply,tone_eval,tone_eval]
  rcases i with ⟨p,l,k⟩
  rcases j with ⟨q,e⟩
  fin_cases k <;> simp [site,idx]

#print axioms site_eval
#print axioms hom_eval

end ADM.Quantum.TorusAtlas.Clip.Pressure
