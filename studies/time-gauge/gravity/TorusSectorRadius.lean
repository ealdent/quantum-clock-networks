import TorusSectorSupport

/-! # A coupling estimate for arbitrary states on any fixed list of radii -/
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

variable {ι : Type} [Fintype ι] (F : ι → AllMode)

def rad (z : Labels) : ι → ℝ := fun i => ‖z (F i)‖

def root (h : ℝ) (μ : AllOcc) : ι → ℝ := fun i => radius h (F i) μ

omit [Fintype ι] in
theorem rad_cont : Continuous (rad F) :=
  continuous_pi fun _ => (continuous_apply _).norm

omit [Fintype ι] in
theorem rad_turn (w : AllMode → ℝ) (t : ℝ) (z : Labels) : rad F (turn w t z) = rad F z := by
  funext i
  simp only [rad,turn,norm_mul,Bargmann.phase_norm,one_mul]

def totalNoise (μ : AllOcc) (z : Labels) := ∑ i, noise (F i) μ z

omit [Fintype ι] in
theorem noise_nn (μ : AllOcc) (i : ι) (z : Labels) : 0 ≤ noise (F i) μ z := by
  unfold noise
  positivity

theorem total_nn (μ : AllOcc) (z : Labels) : 0 ≤ totalNoise F μ z :=
  Finset.sum_nonneg fun i _ => noise_nn F μ i z

theorem total_integral (μ : AllOcc) :
    Integrable (fun z => totalNoise F μ z * Charge.density μ z) (law AllMode) ∧
    (∫ z, totalNoise F μ z * Charge.density μ z ∂law AllMode) = Fintype.card ι := by
  simp_rw [totalNoise,Finset.sum_mul]
  have ht := fun i (_ : i ∈ (Finset.univ : Finset ι)) => (noise_integral (F i) μ).1
  refine ⟨integrable_finset_sum _ ht,?_⟩
  rw [integral_finset_sum _ ht]
  simp [fun i => (noise_integral (F i) μ).2]

theorem near_root (hh : 0 ≤ h) (μ : AllOcc) (z : Labels) {d : ℝ} (hd : 0 < d)
    (hs : h * totalNoise F μ z < d^2) :
    dist (rad F (Real.sqrt h • z)) (root F h μ) < d := by
  apply (dist_pi_lt_iff hd).2
  intro i
  rw [rad,root,Real.dist_eq,Pi.smul_apply,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  apply lt_of_pow_lt_pow_left₀ 2 hd.le
  rw [sq_abs]
  refine (radius_noise hh _ _ _).trans_lt <| lt_of_le_of_lt ?_ hs
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum
    (f:=fun j => noise (F j) μ z) (fun j _ => noise_nn F μ j z) (Finset.mem_univ i)) hh

#print axioms rad_turn
#print axioms total_integral
#print axioms near_root

end ADM.Quantum.AntiWick.Infinite.Packet.Sector
