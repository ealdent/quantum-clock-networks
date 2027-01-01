import GowdyVolumeAccelMass

/-! # The domain of a finite first moment -/
noncomputable section
namespace ADM.Gowdy.VolumeAccel
open History VolumeProp VolumeGraph VolumeRotor VolumeFlow Filter Real MeasureTheory
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 3200
set_option maxRecDepth 3300

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]


theorem mass_abs_x (x : Kin E) (c : ℝ) :
    (∫ q, ‖mass x c q‖) = ‖centered x c‖ := by
  rw [← (mass_x x c).2]
  apply sign_abs
  by_cases hc : c < 0
  · right
    intro q
    refine mul_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
    rw [edge,if_pos hc]
    split <;> norm_num
  · left
    intro q
    refine mul_nonneg ?_ (sq_nonneg _)
    rw [edge,if_neg hc]
    split <;> norm_num

omit [InnerProductSpace ℂ E] in
theorem mass_abs_c (x : Kin E) (q : ℝ) :
    (∫ c, ‖mass x c q‖) = ‖q * ‖x q‖^2‖ := by
  rw [← (mass_c x q).2]
  apply sign_abs
  rcases le_total 0 q with hq|hq
  · left
    intro c
    refine mul_nonneg ?_ (sq_nonneg _)
    rw [congrFun (edge_pos hq) c]
    simp only [Set.indicator]
    split <;> norm_num
  · right
    intro c
    refine mul_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
    rw [congrFun (edge_neg hq) c]
    simp only [Set.indicator]
    split <;> norm_num

def First (x : Kin E) : Prop := Integrable (fun q : ℝ => q * ‖x q‖^2)

def readout (x : Kin E) : ℝ := ∫ q : ℝ, q * ‖x q‖^2

omit [InnerProductSpace ℂ E] in
theorem massDomain (x : Kin E) :
    Integrable (Function.uncurry (mass x)) (volume.prod volume) ↔ First x := by
  constructor
  · intro h
    exact h.integral_prod_right.congr (Eventually.of_forall fun q => (mass_c x q).2)
  intro h
  refine (integrable_prod_iff' (mass_measurable x).aestronglyMeasurable).mpr
    ⟨Eventually.of_forall fun q => (mass_c x q).1,?_⟩
  exact (Integrable.norm h).congr (Eventually.of_forall fun q => (mass_abs_c x q).symm)

theorem first_iff (x : Kin E) : First x ↔ Integrable (centered x) := by
  rw [← massDomain]
  constructor
  · intro h
    exact h.integral_prod_left.congr (Eventually.of_forall fun c => (mass_x x c).2)
  intro h
  refine (integrable_prod_iff (mass_measurable x).aestronglyMeasurable).mpr
    ⟨Eventually.of_forall fun c => (mass_x x c).1,?_⟩
  exact h.norm.congr (Eventually.of_forall fun c => (mass_abs_x x c).symm)

theorem readout_eq {x : Kin E} (hx : First x) : readout x = ∫ c : ℝ, centered x c := by
  have h := integral_integral_swap ((massDomain x).mpr hx)
  simp_rw [fun c => (mass_x x c).2,fun q => (mass_c x q).2] at h
  exact h.symm


#print axioms mass_abs_x
#print axioms mass_abs_c
#print axioms First
#print axioms readout
#print axioms massDomain
#print axioms first_iff
#print axioms readout_eq
end ADM.Gowdy.VolumeAccel
