import TorusSectorFiber

/-! # A compact parameter space for every chart coefficient with arbitrary oscillator widths -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Packet.Sector
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusSpace
open MeasureTheory Charge
open TorusAtlas.Clip.Defect (Escaped limitFilter Concentrated large_sections small_h)
open TorusQuantum (Mode)
variable {K : Set Labels} {ψ : ℝ → ↥neutral} {x : ↥neutral} {h C B : ℝ}

open TorusAtlas (Atlas Ball Coord)
open TorusAtlas.Clip (Window domain domain_iff)
open TensorForm (Index)
open Chart (canonical)
variable {s c a : ℝ} {u : Atlas s c}
variable (b : ScaleTT.Frame) (ρ : TorusQuantum.Width)

abbrev Box (a : ℝ) := (Fin 5 → Icc (-a) a) × (Index → Icc (-a) a)

def load (w : Box a) : Coord :=
  (fun i => (w.1 i).val,BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (fun i => (w.2 i).val) a fun i => by
      rw [Real.norm_eq_abs]
      exact abs_le.mpr (w.2 i).property)

theorem load_shear (w : Box a) (i : Fin 5) : (load w).1 i = (w.1 i).val := rfl
theorem load_wave (w : Box a) (i : Index) : (load w).2 i = (w.2 i).val := rfl

theorem load_bound (ha : 0 ≤ a) (w : Box a) :
    ‖(load w).1‖ ≤ a ∧ ‖(load w).2‖ ≤ a := by
  constructor
  · rw [pi_norm_le_iff_of_nonneg ha]
    intro i
    rw [Real.norm_eq_abs,load_shear]
    exact abs_le.mpr (w.1 i).property
  apply (BoundedContinuousFunction.norm_le ha).mpr
  intro i
  rw [Real.norm_eq_abs,load_wave]
  exact abs_le.mpr (w.2 i).property

theorem load_onto {x : Coord} (ha : 0 ≤ a) (h : ‖x.1‖ ≤ a ∧ ‖x.2‖ ≤ a) :
    ∃ w : Box a, load w = x := by
  have h1 : ∀ i, |x.1 i| ≤ a := fun i => by
    rw [← Real.norm_eq_abs]
    exact (pi_norm_le_iff_of_nonneg ha).mp h.1 i
  have h2 : ∀ i, |x.2 i| ≤ a := fun i => by
    rw [← Real.norm_eq_abs]
    exact (x.2.norm_coe_le_norm _).trans h.2
  refine ⟨(fun i => ⟨x.1 i,abs_le.mp (h1 i)⟩,fun i => ⟨x.2 i,abs_le.mp (h2 i)⟩),
    Prod.ext rfl ?_⟩
  ext i
  rfl

#print axioms load_bound
#print axioms load_onto

end ADM.Quantum.AntiWick.Infinite.Packet.Sector
