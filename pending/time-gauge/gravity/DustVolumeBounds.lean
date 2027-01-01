import DustVolumeAlgebra
import DustCommutatorTest

/-!
# Volume has no uniform bound in any norm with bounded dynamics

A faithful injection into a normed space supplies the norm on the spatial
kernel. The two test vectors for each proposed bound are a power of the
total volume and its image under the unit-lapse Hamiltonian.
-/
noncomputable section
namespace ADM.Quantum.Dust
open Wheeler Wheeler.Positivity
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 170000

variable (u : Interaction) (Λ : ℝ)
variable {K : Type} [NormedAddCommGroup K] [NormedSpace ℂ K]
  {j : spatialKernel →ₗ[ℂ] K}

theorem high_power (c : ℝ) : ∃ n : ℕ, c < 3/4 * (n : ℝ) := by
  obtain ⟨n,h⟩ := exists_nat_gt (4/3*c)
  exact ⟨n, by linarith⟩

theorem volume_large_pair (hj : Function.Injective j) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hH : ∀ x, ‖j (reducedH u Λ x)‖ ≤ a * ‖j x‖) (n : ℕ) (hn : 2*a*b < 3/4 * (n : ℝ)) :
    b * ‖j (volumePower n)‖ < ‖j (reducedVolume (volumePower n))‖ ∨
    b * ‖j (reducedH u Λ (volumePower n))‖ <
      ‖j (reducedVolume (reducedH u Λ (volumePower n)))‖ := by
  have nz : j (volumePower n) ≠ 0 := fun e => volumePower_ne n (hj (e.trans (map_zero _).symm))
  exact large_on_pair ha hb hH nz (volume_eigen u Λ n) hn

theorem volume_unbounded (hj : Function.Injective j) {a : ℝ}
    (hH : ∀ x, ‖j (reducedH u Λ x)‖ ≤ a * ‖j x‖) (b : ℝ) :
    ∃ x : spatialKernel, b * ‖j x‖ < ‖j (reducedVolume x)‖ := by
  have h : ∀ x, ‖j (reducedH u Λ x)‖ ≤ |a| * ‖j x‖ :=
    fun x => (hH x).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))
  obtain ⟨n,hn⟩ := high_power (2 * |a| * |b|)
  have step (x : spatialKernel) : b * ‖j x‖ ≤ |b| * ‖j x‖ :=
    mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)
  rcases volume_large_pair u Λ hj (abs_nonneg a) (abs_nonneg b) h n hn with p | p
  · exact ⟨_, (step _).trans_lt p⟩
  · exact ⟨_, (step _).trans_lt p⟩

theorem no_continuous_volume (hj : Function.Injective j) {a : ℝ}
    (hH : ∀ x, ‖j (reducedH u Λ x)‖ ≤ a * ‖j x‖) (M : K →L[ℂ] K) :
    ¬ ∀ x, M (j x) = j (reducedVolume x) := by
  intro h
  obtain ⟨x,hx⟩ := volume_unbounded u Λ hj hH ‖M‖
  rw [← h] at hx
  exact hx.not_ge (M.le_opNorm _)

#print axioms volume_large_pair
#print axioms volume_unbounded
#print axioms no_continuous_volume
end ADM.Quantum.Dust
