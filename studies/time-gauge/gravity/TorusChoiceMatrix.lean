import TorusChoicePlane

/-! # Off-diagonal change on the actual translation-fixed Hilbert space -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.Choice
open TorusSpace Wheeler Filter Set MeasureTheory
open LatticeCharge (Site)
open TorusUnitary (Path)
open AntiWick.Infinite (AllMode AllOcc neutral ket ket_unit vacuum vacuum_unit End)
open scoped Topology ContDiff Real InnerProductSpace ComplexConjugate ENNReal
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2600
set_option maxHeartbeats 1200000

variable {s c a : ℝ} {u : Atlas s c}
variable (b : ScaleTT.Frame) (ρ : TorusQuantum.Width)

open AntiWick.Infinite (physical physical_matrix physical_norm physical_selfAdjoint physical_order
  law plane matrix coordinate momentum coeff factorials)

def perturb (a : ℝ) (i : Fin 5) : End :=
  physical (bump b ρ a i) (by
    letI := AntiWick.Infinite.allMode_countable
    exact (bump_continuous b ρ a i).measurable) (bump_bound b ρ a i) (bump_invariant b ρ a i)

theorem perturb_norm (a : ℝ) (i : Fin 5) : ‖perturb b ρ a i‖ ≤ 1 :=
  physical_norm _ _ _ _

theorem perturb_hermitian (a : ℝ) (i : Fin 5) : IsSelfAdjoint (perturb b ρ a i) :=
  physical_selfAdjoint _ _ _ _

theorem perturb_order (a : ℝ) (i : Fin 5) (x : neutral) :
    0 ≤ (⟪x,perturb b ρ a i x⟫_ℂ).re ∧
    (⟪x,perturb b ρ a i x⟫_ℂ).re ≤ ‖x‖^2 := by
  suffices h : 0 * ‖x‖^2 ≤ (⟪x,perturb b ρ a i x⟫_ℂ).re ∧
      (⟪x,perturb b ρ a i x⟫_ℂ).re ≤ 1 * ‖x‖^2 by simpa using h
  unfold perturb
  exact physical_order _ _ _ _ (fun _ => gate_nonneg _ _) (fun _ => gate_le _ _) x

/-- Two normalized occupation vectors, with no charge in either case. -/
def occ (i : Fin 5) (j : Bool) : AllOcc :=
  if j then {Sum.inl i} else 0

theorem occ_neutral (i : Fin 5) (j : Bool) : momentum (occ i j) = 0 := by
  ext t
  cases j <;> simp [momentum,occ,AntiWick.Infinite.component]

def low (i : Fin 5) (j : Bool) : ↥neutral := ket _ (occ_neutral i j)

theorem low_unit (i : Fin 5) (j : Bool) : ‖low i j‖ = 1 := ket_unit _ _

theorem low_vacuum (i : Fin 5) : low i false = vacuum := rfl

theorem coeff_occ (i : Fin 5) (j : Bool) (z : Labels) :
    coeff (occ i j) z = basisPoly j (z (.inl i)) := by
  cases j <;> simp [occ,basisPoly,coeff,factorials,Bargmann.mono]

theorem perturb_matrix (a : ℝ) (i : Fin 5) (j l : Bool) :
    ⟪low i j,perturb b ρ a i (low i l)⟫_ℂ = ∫ z, entry a (gain b ρ) j l z ∂plane := by
  rw [low,low,perturb,physical_matrix,AntiWick.Infinite.matrix,← AntiWick.Infinite.coordinate (Sum.inl i : AllMode),
    integral_map (measurable_pi_apply _).aemeasurable (entry_cont _ _ _ _).aestronglyMeasurable]
  simp only [coeff_occ,entry,bump]

theorem signal (ha : 0 < a) (i : Fin 5) :
    0 < (⟪low i true,perturb b ρ a i vacuum⟫_ℂ).re := by
  rw [← low_vacuum i,perturb_matrix]
  exact entry_positive ha (gain_pos b ρ)

def tail (a : ℝ) : ℝ := 8 * Real.exp (-(a^2 * ρ.val^2) / (2*b.hbar))

theorem perturb_small (ha : 0 < a) (i : Fin 5) (j l : Bool) :
    ‖⟪low i j,perturb b ρ a i (low i l)⟫_ℂ‖ ≤ tail b ρ a := by
  have e : -(a / gain b ρ)^2 = -(a^2 * ρ.val^2) / (2*b.hbar) := by
    rw [gain,div_pow,div_pow,mul_pow,Real.sq_sqrt (by norm_num),ScaleTT.Frame.hbar]
    have h := b.positive
    have k := ρ.property
    field_simp
  rw [perturb_matrix,tail,← e]
  exact entry_small ha (gain_pos b ρ) j l

#print axioms perturb_order
#print axioms perturb_matrix
#print axioms signal
#print axioms perturb_small

end ADM.Quantum.TorusAtlas.Clip.Choice
