import TorusCounterflowScale

/-! # Concentration of all measured radii in the single-particle compensation example -/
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

def target (r : ℝ) (b : Bool) : Labels := fun i => if i = low b then (r:ℂ) else 0

def launch (r : ℝ) (b : Bool) (h : ℝ) := packet (level r h) b

theorem intensity (hr : 0 < r) (b : Bool) (i : AllMode) :
    Tendsto (fun h => h * (((occ (level r h) b).count i : ℝ) + 1))
      (𝓝[>] (0:ℝ)) (𝓝 (‖target r b i‖^2)) := by
  by_cases hi : i = low b
  · subst i
    simp only [target,if_true,Complex.norm_real,Real.norm_eq_abs,sq_abs,count_low]
    refine (mass_limit hr).congr fun h => ?_
    simp only [massAt,Nat.cast_add,Nat.cast_ofNat]
    ring
  rw [target,if_neg hi,norm_zero,zero_pow (by decide : 2 ≠ 0)]
  have ht : Tendsto (fun h : ℝ => h * 2) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [zero_mul] using ((tendsto_id : Tendsto (fun h : ℝ => h) (𝓝 0) (𝓝 0)).mono_left
      nhdsWithin_le_nhds).mul_const 2
  refine squeeze_zero' ?_ ?_ ht
  · filter_upwards [self_mem_nhdsWithin] with h hh
    exact mul_nonneg (le_of_lt hh) (by positivity)
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hn : ((occ (level r h) b).count i : ℝ) ≤ 1 := by exact_mod_cast count_other _ b hi
  exact mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hh)

theorem root_limit {ι : Type} (F : ι → AllMode) (hr : 0 < r) (b : Bool) :
    Tendsto (fun h => Sector.root F h (occ (level r h) b))
      (𝓝[>] (0:ℝ)) (𝓝 (Sector.rad F (target r b))) := by
  apply tendsto_pi_nhds.mpr
  intro i
  simpa only [Real.sqrt_sq (norm_nonneg _)] using (intensity hr b (F i)).sqrt

#print axioms intensity
#print axioms root_limit

end ADM.Quantum.AntiWick.Infinite.Packet.Counterflow
