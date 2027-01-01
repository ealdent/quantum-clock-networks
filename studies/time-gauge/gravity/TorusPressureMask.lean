import TorusPressureSelect

/-! # The two selected slots and their interpolation rectangle -/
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

def mask (g : Fin 5) (j : Site) (r t : ℝ) (x : Coord) : Coord :=
  x - hom g x - siteAt j x + r • hom g x + t • siteAt j x

theorem mask_hom (g : Fin 5) (j : Site) (r t : ℝ) (x : Coord) (i : Fin 5) :
    (mask g j r t x).1 i = if i = g then r * x.1 i else x.1 i := by
  simp only [mask,Prod.fst_add,Prod.fst_sub,Prod.smul_fst,Pi.add_apply,Pi.sub_apply,
    Pi.smul_apply,site_hom,Pi.zero_apply,smul_eq_mul,hom_eval]
  split <;> ring

theorem mask_site (g : Fin 5) (j : Site) (r t : ℝ) (x : Coord) (i : Index) :
    (mask g j r t x).2 i = if site i = j then t * x.2 i else x.2 i := by
  simp only [mask,Prod.snd_add,Prod.snd_sub,Prod.smul_snd,BoundedContinuousFunction.add_apply,
    BoundedContinuousFunction.sub_apply,BoundedContinuousFunction.smul_apply,hom_wave,
    show (0 : Sequence) i = 0 from rfl,smul_eq_mul,site_eval]
  split <;> ring

theorem mask_le (g : Fin 5) (j : Site) {r t : ℝ} (hr : Signal.band r)
    (ht : Signal.band t) {x : Coord} (h : ‖x.1‖ ≤ a ∧ ‖x.2‖ ≤ a) :
    ‖(mask g j r t x).1‖ ≤ a ∧ ‖(mask g j r t x).2‖ ≤ a := by
  have ha := (norm_nonneg _).trans h.2
  rw [pi_norm_le_iff_of_nonneg ha,BoundedContinuousFunction.norm_le ha]
  constructor
  · intro i
    rw [mask_hom]
    have hi := (norm_le_pi_norm x.1 i).trans h.1
    split
    · rw [norm_mul,Real.norm_eq_abs r]
      exact (mul_le_of_le_one_left (norm_nonneg _) hr).trans hi
    · exact hi
  · intro i
    rw [mask_site]
    have hi := (x.2.norm_coe_le_norm i).trans h.2
    split
    · rw [norm_mul,Real.norm_eq_abs t]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht).trans hi
    · exact hi

#print axioms mask_le

end ADM.Quantum.TorusAtlas.Clip.Pressure
