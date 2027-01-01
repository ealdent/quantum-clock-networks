import GowdyVolumeConcentrationGrid

/-! # Regulator-independent modulus for the mean action -/
noncomputable section
namespace ADM.Gowdy.VolumeConcentration
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Set VolumeProp VolumeInfluence VolumePhase
open scoped InnerProductSpace ComplexConjugate
variable {s t h : ℝ}

open VolumeTrial VolumeSharp VolumeRotor VolumeLimit

theorem impulse_gap (N m : ℕ) [NeZero N] [NeZero m] (hbar : ℝ) {δ η a b : ℝ}
    (hδ : 0 < δ) (hη : 0 < η) (hh : 0 ≤ h) (ha : a ≤ h) (hb : b ≤ h) :
    dist (impulse N m δ η hbar a) (impulse N m δ η hbar b) ≤
      ceiling (cost hbar 0) h * dist a b := by
  have hc := μ_continuous (regulator N m δ η hbar) (state N m δ η hbar) N
  rw [dist_eq_norm,Real.dist_eq,impulse,VolumePhase.action,VolumePhase.action,
    intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable 0 a)
      (hc.intervalIntegrable 0 b)]
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
  rw [Real.norm_eq_abs,abs_of_nonneg (μ_nonneg _ _ _ _)]
  exact energy_le N m hbar hδ hη hh (hx.2.trans (max_le hb ha))

variable {N m : ℕ → ℕ} {δ η : ℕ → ℝ} {hbar : ℝ}
  [∀ i, NeZero (N i)] [∀ i, NeZero (m i)]

theorem control (N m : ℕ → ℕ) [∀ i, NeZero (N i)] [∀ i, NeZero (m i)]
    (hbar : ℝ) (hδ : ∀ n, 0 < δ n) (hη : ∀ n, 0 < η n) :
    Control (fun n => impulse (N n) (m n) (δ n) (η n) hbar) := by
  intro x ε hε
  let h := |x|+1
  have hx : x < h := lt_add_of_le_of_pos (le_abs_self _) one_pos
  have hm := ((continuous_const (y := ceiling (cost hbar 0) h)).mul
    ((continuous_const (y := x)).dist continuous_id)).tendsto x
  simp only [id_eq,dist_self,mul_zero] at hm
  filter_upwards [hm.eventually_lt_const hε,gt_mem_nhds hx] with y hy he n
  exact (impulse_gap (N n) (m n) hbar (hδ n) (hη n) (by unfold h; positivity)
    hx.le he.le).trans_lt hy

theorem uniform_action (hδ : ∀ n, 0 < δ n) (hη : ∀ n, 0 < η n) {d : ℝ → ℝ}
    (ht : ∀ t, Tendsto (fun n => impulse (N n) (m n) (δ n) (η n) hbar t)
      atTop (𝓝 (d t))) :
    TendstoLocallyUniformly (fun n => impulse (N n) (m n) (δ n) (η n) hbar) d atTop :=
  locally (control N m hbar hδ hη) ht

#print axioms impulse_gap
#print axioms control
#print axioms uniform_action

end ADM.Gowdy.VolumeConcentration
