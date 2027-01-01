import LatticeChartSpace

/-! # The reduced Hamiltonian vector field in the finite TT chart

The independent variable is log scale.  Adjoining it with velocity one
makes the field autonomous without introducing a conjugate clock momentum.
The multiplier κ acts only on the TT equations.
-/
noncomputable section
namespace ADM.Quantum.LatticeChart
open TorusSpace Wheeler Filter
open LatticeCharge (Site)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 680000

variable {S : Finset Site}

/-- Coordinate vector at one wave, polarization and real quadrature. -/
def unitCoord (i : ↥S) (b : Fin 2) : Coord S := by
  classical
  exact fun k a => if a = b then (if k = i then 1 else 0) else 0

def xPartial (H : Input S → ℝ) (d : Input S) (i : ↥S) (b : Fin 2) : ℝ :=
  fderiv ℝ H d (0, unitCoord i b, 0)

def pPartial (H : Input S → ℝ) (d : Input S) (i : ↥S) (b : Fin 2) : ℝ :=
  fderiv ℝ H d (0, 0, unitCoord i b)

/-- The Hamiltonian is κH. The default normalization is κ = 1. -/
def canonicalField (κ : ℝ) (H : Input S → ℝ) (d : Input S) : Input S :=
  (1, fun i b => κ * pPartial H d i b, fun i b => -(κ * xPartial H d i b))

theorem canonicalField_smooth (κ : ℝ) {H : Input S → ℝ} {d : Input S}
    (hH : ContDiffAt ℝ ∞ H d) : ContDiffAt ℝ ∞ (canonicalField κ H) d := by
  have hD : ContDiffAt ℝ ∞ (fderiv ℝ H) d := hH.fderiv_right (by simp)
  unfold canonicalField xPartial pPartial
  refine contDiffAt_const.prodMk (ContDiffAt.prodMk ?_ ?_)
  · exact contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun b =>
      contDiffAt_const.mul (hD.clm_apply contDiffAt_const)
  · exact contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun b =>
      (contDiffAt_const.mul (hD.clm_apply contDiffAt_const)).neg

/-- Expansion of a vertical variation. No term differentiates the clock. -/
theorem vertical_fderiv (H : Input S → ℝ) (d : Input S) (y q : Coord S) :
    fderiv ℝ H d (0,y,q) =
      ∑ i : ↥S, ∑ b : Fin 2, (y i b * xPartial H d i b + q i b * pPartial H d i b) := by
  classical
  have e : (0,y,q) = ∑ i : ↥S, ∑ b : Fin 2,
      (y i b • ((0,unitCoord i b,0) : Input S) + q i b • ((0,0,unitCoord i b) : Input S)) := by
    ext <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, unitCoord, mul_ite,
      -Fin.sum_univ_two, -Finset.univ_eq_attach]
  rw [e]
  simp only [xPartial, pPartial, map_sum, map_add, map_smul, smul_eq_mul]

/-- Pairing the velocity with any vertical test gives the differential
of κH in that direction, in the ADM convention Ω((v,p),(y,q)) = q·v − p·y. -/
theorem canonicalField_pair (κ : ℝ) (H : Input S → ℝ) (d : Input S) (y q : Coord S) :
    (∑ i : ↥S, ∑ b : Fin 2, (q i b * (canonicalField κ H d).2.1 i b -
      (canonicalField κ H d).2.2 i b * y i b)) = κ * fderiv ℝ H d (0,y,q) := by
  rw [vertical_fderiv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [canonicalField]
  ring

private theorem fst_velocity {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {γ : ℝ → E × F} {v : E × F} {t : ℝ}
    (h : HasDerivAt γ v t) : HasDerivAt (fun r => (γ r).1) v.1 t :=
  (ContinuousLinearMap.fst ℝ E F).hasFDerivAt.comp_hasDerivAt t h

private theorem snd_velocity {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {γ : ℝ → E × F} {v : E × F} {t : ℝ}
    (h : HasDerivAt γ v t) : HasDerivAt (fun r => (γ r).2) v.2 t :=
  (ContinuousLinearMap.snd ℝ E F).hasFDerivAt.comp_hasDerivAt t h

/-- Equivalence with all the scalar Hamilton equations, including the clock.
This also lets scalar competitors enter the uniqueness theorem. -/
theorem canonicalField_iff {κ : ℝ} {H : Input S → ℝ} {γ : ℝ → Input S} {t : ℝ} :
    HasDerivAt γ (canonicalField κ H (γ t)) t ↔
      HasDerivAt (fun r => (γ r).1) 1 t ∧
      (∀ (i : ↥S) (b : Fin 2),
        HasDerivAt (fun r => (γ r).2.1 i b) (κ * pPartial H (γ t) i b) t) ∧
      (∀ (i : ↥S) (b : Fin 2),
        HasDerivAt (fun r => (γ r).2.2 i b) (-(κ * xPartial H (γ t) i b)) t) := by
  constructor
  · intro h
    refine ⟨fst_velocity h, fun i => ?_, fun i => ?_⟩
    · exact hasDerivAt_pi.mp (hasDerivAt_pi.mp (fst_velocity (snd_velocity h)) i)
    · exact hasDerivAt_pi.mp (hasDerivAt_pi.mp (snd_velocity (snd_velocity h)) i)
  · rintro ⟨ht,hx,hp⟩
    exact ht.prodMk ((hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr (hx i)).prodMk
      (hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr (hp i)))

#print axioms canonicalField_smooth
#print axioms vertical_fderiv
#print axioms canonicalField_pair
#print axioms canonicalField_iff
end ADM.Quantum.LatticeChart
