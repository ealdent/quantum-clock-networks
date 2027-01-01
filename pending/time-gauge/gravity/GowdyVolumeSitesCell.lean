import GowdyVolumeSitesLocal

/-! # The polynomial on two adjacent sites after normalizing the wave generator -/
noncomputable section
namespace ADM.Gowdy.VolumeSites
open VolumeGraph VolumeRotor VolumeProp
open scoped InnerProductSpace
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3200
set_option maxRecDepth 3200
open VolumeInfluence (comm Rate)

def cellBound (K h : ℝ) :=
  2*K*K + 2*(2*(K+K)*K)*(2*K*(K+K)) +
    Real.exp h ^ 2 * (2*(K+K)*(K+K) + 2*(2*K*K)*(2*K*K))

theorem cellBound_nonneg {K : ℝ} (hK : 0 ≤ K) (h : ℝ) : 0 ≤ cellBound K h := by
  unfold cellBound
  positivity

variable {R : Type} [NormedRing R] {N : ℕ}
  {G : ZMod N × Fin 7 → R} {Z : ZMod N → R} {K V d : ℝ} {Y : R}

variable [NormedSpace ℝ R] [IsScalarTower ℝ R R] [SMulCommClass ℝ R R]

def scaledCell (G : ZMod N × Fin 7 → R) (t : ℝ) (i : ZMod N) : R :=
  let dq := G (i+1,1) - G (i,1)
  let p := G (i,2)
  let dψ := G (i+1,3) - G (i,3)
  let M := G (i,4)
  let up := G (i,5)
  let down := G (i,6)
  p*p + (dψ*up)*(up*dψ) + Real.exp t ^ 2 • (dq*dq + (M*down)*(down*M))

def hamCell (G : ZMod N × Fin 7 → R) (t : ℝ) (i : ZMod N) : R :=
  G (i,2) + scaledCell G t i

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
  exact ((hp.mul hp).add ((hdψ.mul hup).mul (hup.mul hdψ))).add
    (((hdq.mul hdq).add ((hM.mul hdown).mul (hdown.mul hM))).smul he)

theorem hamControl (G : ZMod N × Fin 7 → R) (K : ℝ) {t h : ℝ} (ht : t ≤ h) :
    CellControl G K (hamCell G t) (K + cellBound K h) := by
  intro i Y d hf
  exact (hf i (Or.inl rfl) 2 (by decide)).add (scaledControl G K ht i Y d hf)


#print axioms cellBound
#print axioms cellBound_nonneg
#print axioms scaledCell
#print axioms hamCell
#print axioms scaledControl
#print axioms hamControl
end ADM.Gowdy.VolumeSites
