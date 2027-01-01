import TorusCanonicalAutonomousPower
import TorusCanonicalAutonomousGroup
import TorusCanonicalAutonomousDistribution
/-! # Exact launch energy of the autonomous count register -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Autonomous
open Filter Set Successive Trigger
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick.Infinite (neutral End)
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 750000

variable {ι κ : Type} [Fintype ι] {A : ι → Type} [∀ i, Fintype (A i)]
    {m : Program A κ} {V : Pathway A} {idx : ℕ → ι}
variable {d : ℕ}

theorem blank_laplace (d : ℕ) : laplace (programWave d 0) ∅ = (d : ℂ) := by
  simp [laplace,wave_blank,toggle]

omit [Fintype ι] in
theorem entry_energy (hv : Solves m V) (h : Route m idx) (d : ℕ) (x : System) :
    let z := spread (stages V idx d) x (programWave d 0)
    (⟪z,constraint (cube h d) z⟫_ℂ).re = (2*d:ℝ) * ‖x‖^2 := by
  dsimp only
  rw [cube_action hv,PiLp.inner_apply,Finset.sum_eq_single (∅ : Face d)]
  · rw [spread_at,spread_at,wave_blank,if_pos rfl,one_smul,blank_laplace,inner_smul_right]
    have hr : ∀ z : Bank (vertex A idx d (∅ : Face d)), (⟪z,z⟫_ℂ).re = ‖z‖^2 :=
      fun _ => inner_self_eq_norm_sq (𝕜:=ℂ) _
    rw [show 2*(d:ℂ) = ((2*(d:ℝ):ℝ):ℂ) by push_cast; rfl,Complex.re_ofReal_mul,hr,
      LinearIsometry.norm_map]
  · intro S _ hs
    rw [spread_at,wave_blank,if_neg hs,zero_smul,inner_zero_left]
  simp

theorem stack_bound {φ F : Type} [Fintype φ] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {D : φ → F →L[ℂ] F} {C : ℝ} (hc : 0 ≤ C) (hd : ∀ i, ‖D i‖ ≤ C) : ‖stack D‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun x => ?_
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [PiLp.norm_sq_eq_of_L2,mul_pow,PiLp.norm_sq_eq_of_L2,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [stack_at,←mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) ((D i).le_of_opNorm_le (hd i) _) _

#print axioms blank_laplace
#print axioms entry_energy
#print axioms stack_bound

end ADM.Quantum.Osgood.Quadratic.Canonical.Autonomous
