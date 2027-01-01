import GowdyVolumeMovingModel
import GowdyVolumeSites

/-! # Local polynomial structure of the normalized moving generator

The two momentum squares have coefficient one. The two spatial
differences are weighted by the square of the exponential of log area.
The weights under the adjoints are kept in the order of multiplication.
-/
noncomputable section
namespace ADM.Gowdy.VolumeMoving
open VolumeGraph (fixed spacing spacing_pos square square_sa square_inner square_smul diff)
open VolumeProp
open scoped InnerProductSpace
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3200
set_option maxRecDepth 3200
open VolumeRotor (Space SiteOp lattice)
open VolumeSites (X Valid CellControl Distant)
open VolumeInfluence (comm Rate)

def cellBound (K h : ℝ) :=
  2*K*K + 2*(2*K*K)*(2*K*K) +
    Real.exp h ^ 2 * (2*(K+K)*(K+K) + 2*(2*(K+K)*K)*(2*K*(K+K)))

theorem cellBound_nonneg {K : ℝ} (hK : 0 ≤ K) (h : ℝ) : 0 ≤ cellBound K h := by
  unfold cellBound
  positivity

variable {R : Type} [NormedRing R] {N : ℕ}
variable [NormedSpace ℝ R] [IsScalarTower ℝ R R] [SMulCommClass ℝ R R]

def scaledCell (G : ZMod N × Fin 7 → R) (t : ℝ) (i : ZMod N) : R :=
  let dq := G (i+1,1) - G (i,1)
  let p := G (i,2)
  let dψ := G (i+1,3) - G (i,3)
  let M := G (i,4)
  let up := G (i,5)
  let down := G (i,6)
  p*p + (M*down)*(down*M) + Real.exp t ^ 2 • (dq*dq + (dψ*up)*(up*dψ))

theorem scaledControl (G : ZMod N × Fin 7 → R) (K : ℝ) {t h : ℝ} (ht : t ≤ h) :
    CellControl G K (scaledCell G t) (cellBound K h) := by
  intro i Y d hf
  have h₀ := hf i (Or.inl rfl)
  have h₁ := hf (i+1) (Or.inr rfl)
  have hdq := (h₁ 1 (by decide)).sub (h₀ 1 (by decide))
  have hp := h₀ 2 (by decide)
  have hdψ := (h₁ 3 (by decide)).sub (h₀ 3 (by decide))
  have hM := h₀ 4 (by decide)
  have hup := h₀ 5 (by decide)
  have hdown := h₀ 6 (by decide)
  have he : |Real.exp t ^ 2| ≤ Real.exp h ^ 2 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr ht) _
  exact ((hp.mul hp).add ((hM.mul hdown).mul (hdown.mul hM))).add
    (((hdq.mul hdq).add ((hdψ.mul hup).mul (hup.mul hdψ))).smul he)


#print axioms cellBound
#print axioms cellBound_nonneg
#print axioms scaledCell
#print axioms scaledControl
end ADM.Gowdy.VolumeMoving
