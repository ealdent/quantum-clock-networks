import TorusQuadraticLaunchRadial
import TorusQuadraticBridgeMoment
/-! A radial pointwise majorant controls the uncompressed square of a probe. -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic
open Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate
open AntiWick (Fock basis basis_left)
open AntiWick.Infinite (AllMode AllOcc Space neutral analyze law)
open AntiWick.Infinite.Occupation (ParticleCap fock_mass raised raised_sq raised_analyze_ae)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {ι : Type} [Fintype ι] {x : Space} {N : ℕ} {D : ℝ}

theorem launch_square (hc : ParticleCap x N) (hx : ‖x‖ ≤ 1) (e : ι ↪ AllMode)
    (G : Probe AllMode) (hb : ∀ z, |G.value z| ≤ D * (1 + launchRadius e z)) :
    square G x ≤ (2 * D * ((Fintype.card ι:ℝ)+N+1))^2 := by
  let B := (Fintype.card ι:ℝ)+N+1
  have hB : 1 ≤ B := le_add_of_nonneg_left (by positivity)
  have hx2 : ‖x‖^2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hx
  have hi := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (analyze AllMode x))).mp
    (Lp.memLp (analyze AllMode x))
  obtain ⟨hr,hq⟩ := launch_radial hc e
  let H := G.product G
  rw [square,expect,Probe.op,AntiWick.Infinite.diagonal,Complex.ofReal_re]
  refine (integral_mono
    (AntiWick.Infinite.diagonal_integrable H.value H.measurable H.bounded x)
    ((hi.add hr).const_mul (2 * D^2)) ?_).trans ?_
  · intro z
    change G.value z * G.value z * _ ≤ 2 * D^2 * (_ + _)
    rw [← sq,← sq_abs]
    have hu := pow_le_pow_left₀ (abs_nonneg _) (hb z) 2
    rw [mul_pow] at hu
    calc
      _ ≤ D^2 * (2 * (1^2 + launchRadius e z ^ 2)) * ‖analyze AllMode x z‖^2 :=
        mul_le_mul_of_nonneg_right (hu.trans
          (mul_le_mul_of_nonneg_left add_sq_le (sq_nonneg _))) (sq_nonneg _)
      _ = _ := by ring
  · simp only [Pi.add_apply]
    rw [integral_const_mul,integral_add hi hr,AntiWick.Infinite.resolution_sq]
    have he : 1 ≤ B^2 := one_le_pow₀ hB
    have hh : ‖x‖^2 + (∫ z, launchRadius e z ^ 2 * ‖analyze AllMode x z‖^2 ∂law AllMode) ≤
        B^2 + B^2 := add_le_add (hx2.trans he) (hq.trans
        (mul_le_of_le_one_right (sq_nonneg _) hx2))
    exact (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 2 * D^2)).trans_eq (by
      dsimp only [B]; ring)

#print axioms launch_square

end ADM.Quantum.Osgood.Quadratic
