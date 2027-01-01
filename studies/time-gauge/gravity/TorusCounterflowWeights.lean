import TorusCounterflowAverage

/-! # The full number distribution of a neutral phase pair -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Packet.Counterflow
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open MeasureTheory TorusSpace
open Charge (outside wave budget radius)
open Sector (Supported carrier carrier_iff Restricted vacuumSet)
open TorusAtlas.Clip.Defect (Escaped Regular)
open TorusAtlas.Clip.Boundary (particles)
open TorusRead (balanced balanced_unit)
open TorusAtlas (Atlas Ball Coord)
open TorusAtlas.Clip (Window domain domain_iff)
open Chart (canonical)
variable {s c a r h : ℝ} {u : Atlas s c}

variable {z : ℂ}

theorem weights (r h : ℝ) (hz : ‖z‖ = 1) (μ : AllOcc) :
    ‖(pair r z h).val μ‖^2 =
      (if μ = occ (level r h) true then (1:ℝ)/2 else 0) +
      (if μ = occ (level r h) false then (1:ℝ)/2 else 0) := by
  rw [← basis_left]
  simp only [pair,balanced,Submodule.coe_smul_of_tower,Submodule.coe_add,launch,packet,
    ket,inner_smul_right,inner_add_right,
    orthonormal_iff_ite.mp (basis AllMode).orthonormal]
  have hn := occ_ne (level r h)
  by_cases h1 : μ = occ (level r h) true
  · subst μ
    simp [hn,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  by_cases h2 : μ = occ (level r h) false
  · subst μ
    simp [hn.symm,hz,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  simp [h1,h2]

theorem number_mean (r h : ℝ) (hz : ‖z‖ = 1) (f : AllOcc → ℝ) :
    HasSum (fun μ => ‖(pair r z h).val μ‖^2 * f μ)
      ((f (occ (level r h) true)+f (occ (level r h) false))/2) := by
  rw [add_div]
  apply ((hasSum_ite_eq (occ (level r h) true) (f (occ (level r h) true)/2)).add
    (hasSum_ite_eq (occ (level r h) false) (f (occ (level r h) false)/2))).congr_fun
  intro μ
  rw [weights r h hz,add_mul]
  split_ifs with h1 h2 <;> simp_all <;> ring

theorem zero_mean (r h : ℝ) (hz : ‖z‖ = 1) (S : Finset Site) (j : I) :
    Sector.mean (pair r z h) (fun μ => outside S j (h,μ)) = 0 := by
  rw [Sector.mean,(number_mean r h hz (fun μ => outside S j (h,μ))).tsum_eq,outside_flip]
  ring

#print axioms weights
#print axioms number_mean
#print axioms zero_mean

end ADM.Quantum.AntiWick.Infinite.Packet.Counterflow
