import TorusCanonicalRotation

/-! Uniform finite-site approximation of arbitrary occupations, including
inputs with infinitely many occupied modes in their support. -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Classical
open LatticeCharge (Site)
open AntiWick (basis basis_left)
open AntiWick.Infinite (AllMode AllOcc Space neutral End)
open AntiWick.Infinite.Occupation (ParticleCap fock_mass)
open Pair (gain waveAngle)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1200000

variable {i : Site} {j : AllMode} {μ : AllOcc} {x : Space} {θ φ : Site → ℝ}
  {s c t : ℝ} {A : Finset Site}
variable {ε : ℝ}

theorem eventually_energy (μ : AllOcc) :
    ∀ᶠ A : Finset Site in atTop, ∀ θ, energy (only A θ) μ = energy θ μ := by
  induction μ using Multiset.induction_on with
  | empty => exact Eventually.of_forall fun _ _ => by simp [energy]
  | cons j μ ih =>
    rcases j with k|⟨i,d⟩
    · filter_upwards [ih] with A hA θ
      rw [energy_cons,energy_cons,hA]
      rfl
    filter_upwards [ih,eventually_ge_atTop ({i} : Finset Site)] with A hA hi θ
    have hj : i ∈ A := hi (Finset.mem_singleton_self _)
    rw [energy_cons,energy_cons,hA]
    simp only [slotAngle,only,if_pos hj]

private theorem estimate (U V : Motion) (x y : Space) :
    ‖U x - V x‖ ≤ ‖U y - V y‖ + 2 * dist x y := by
  have h := (dist_triangle (U x) (U y) (V x)).trans
    (add_le_add le_rfl (dist_triangle (U y) (V y) (V x)))
  rw [U.isometry.dist_eq,V.isometry.dist_eq,dist_comm y x,dist_eq_norm (U x),
    dist_eq_norm (U y)] at h
  linarith only [h]

theorem only_uniform (x : Space) (he : 0 < ε) :
    ∀ᶠ A : Finset Site in atTop, ∀ θ : Site → ℝ,
      ‖rotate (only A θ) x - rotate θ x‖ < ε := by
  have ht : Tendsto (fun I => AntiWick.project I x) atTop (𝓝 x) := by
    simp only [AntiWick.project_apply]
    exact (basis AllMode).hasSum_repr x
  obtain ⟨I,hI⟩ := (ht.eventually (Metric.ball_mem_nhds x (half_pos he))).exists
  have h₀ : dist x (AntiWick.project I x) < ε/2 := by
    rw [dist_comm]
    exact Metric.mem_ball.mp hI
  filter_upwards [(eventually_all_finset I).mpr fun μ _ => eventually_energy μ] with A hA θ
  have heq : rotate (only A θ) (AntiWick.project I x) = rotate θ (AntiWick.project I x) := by
    rw [AntiWick.project_apply,map_sum,map_sum]
    refine Finset.sum_congr rfl fun μ hμ => ?_
    rw [map_smul,map_smul,rotate_basis,rotate_basis,hA μ hμ θ]
  refine (estimate _ _ _ (AntiWick.project I x)).trans_lt ?_
  rw [heq,sub_self,norm_zero,zero_add]
  linarith only [h₀]

theorem only_compact {K : Set Space} (hK : IsCompact K) (he : 0 < ε) :
    ∀ᶠ A : Finset Site in atTop, ∀ x ∈ K, ∀ θ : Site → ℝ,
      ‖rotate (only A θ) x - rotate θ x‖ < ε := by
  obtain ⟨R,_,hR,hcov⟩ := hK.finite_cover_balls (show 0 < ε/4 by positivity)
  filter_upwards [(eventually_all_finite hR).mpr (fun x _ => only_uniform x (half_pos he))]
    with A hA x hx θ
  obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (hcov hx)
  refine (estimate _ _ _ y).trans_lt ?_
  linarith only [hA y hy θ,Metric.mem_ball.mp hxy]

theorem elapsed_bound (s c : ℝ) {a t : ℝ} (ht : |t| ≤ a) :
    |elapsed s c t| ≤ |(-4/c)*Real.exp (-s)| * (1 + Real.exp a) := by
  rw [elapsed,abs_mul]
  refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) (abs_nonneg _)
  rw [abs_one,abs_of_pos (Real.exp_pos _)]
  exact add_le_add le_rfl (Real.exp_le_exp.mpr ((neg_le_abs t).trans ht))

#print axioms eventually_energy
#print axioms only_uniform
#print axioms only_compact
#print axioms elapsed_bound
end ADM.Quantum.Osgood.Quadratic.Canonical
