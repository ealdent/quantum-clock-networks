import TorusSignalMoments

/-! # Keep the two charged modes independent of the whole remaining infinite tower -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Signal
open Filter MeasureTheory Set
open scoped Topology Real ContDiff BigOperators ComplexConjugate InnerProductSpace ENNReal
set_option synthInstance.maxHeartbeats 245000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1100000
open LatticeCharge (Site)
open ProbabilityTheory

def sees (S : Set AllMode) : MeasurableSpace Labels :=
  ⨆ i ∈ S, MeasurableSpace.comap (fun z : Labels => z i) inferInstance

theorem sees_coord {S : Set AllMode} {i : AllMode} (hi : i ∈ S) :
    Measurable[sees S] (fun z : Labels => z i) :=
  measurable_iff_comap_le.mpr (le_iSup₂_of_le i hi le_rfl)

private theorem sees_le (S : Set AllMode) : sees S ≤ (inferInstance : MeasurableSpace Labels) :=
  iSup₂_le fun i _ => measurable_iff_comap_le.mp (measurable_pi_apply i)

theorem split_integral {S : Set AllMode} {f g : Labels → ℝ}
    (hf : Measurable[sees S] f) (hg : Measurable[sees Sᶜ] g) :
    (∫ z, f z * g z ∂law AllMode) =
      (∫ z, f z ∂law AllMode) * ∫ z, g z ∂law AllMode := by
  have hind : Indep (sees S) (sees Sᶜ) (law AllMode) :=
    indep_iSup_of_disjoint
      (fun i => measurable_iff_comap_le.mp (measurable_pi_apply i))
      coordinates_independent.iIndep disjoint_compl_right
  have hi : IndepFun f g (law AllMode) := by
    apply (IndepFun_iff _ _ _).mpr
    intro s t hs ht
    exact (Indep_iff _ _ _).mp hind _ _ ((measurable_iff_comap_le.mp hf) _ hs)
      ((measurable_iff_comap_le.mp hg) _ ht)
  exact hi.integral_mul_eq_mul_integral (hf.mono (sees_le _) le_rfl).aestronglyMeasurable
    (hg.mono (sees_le _) le_rfl).aestronglyMeasurable

def pairSet (j : Site) : Set AllMode := {.inr (j,true),.inr (j,false)}

theorem pair_left (j : Site) : Measurable[sees (pairSet j)] (plus j) :=
  sees_coord (by simp [pairSet])

theorem pair_right (j : Site) : Measurable[sees (pairSet j)] (minus j) :=
  sees_coord (by simp [pairSet])

theorem sees_kernel (j : Site) : Measurable[sees (pairSet j)] (kernel j) := by
  letI := sees (pairSet j)
  exact ((((pair_left j).norm.pow_const 2).mul ((pair_right j).norm.pow_const 2)).sub
    measurable_const).sub (measurable_const.mul
      (Complex.measurable_re.comp ((pair_left j).mul (pair_right j))))

theorem sees_shear (g : Fin 5) (j : Site) : Measurable[sees (pairSet j)ᶜ] (shear g) :=
  sees_coord (by simp [pairSet])

theorem clipped_meas (g : Fin 5) (j : Site) (s t : ℝ) : Measurable (change g j s t) := by
  apply measurable_pi_lambda
  rintro (i|⟨k,b⟩)
  · by_cases h : i = g <;> simp only [change,h,if_true,if_false] <;> fun_prop
  by_cases h : k = j <;> simp only [change,h,if_true,if_false] <;> fun_prop

theorem sees_zero (g : Fin 5) (j : Site) (s : ℝ) :
    Measurable[sees (pairSet j)ᶜ] (change g j s 0) := by
  letI := sees (pairSet j)ᶜ
  apply measurable_pi_lambda
  rintro (i|⟨k,b⟩)
  · have hi := sees_shear i j
    unfold shear at hi
    by_cases h : i = g
    · simp only [change,h,if_true]
      exact measurable_const.smul (sees_shear _ _)
    simp only [change,h,if_false]
    exact hi
  by_cases h : k = j
  · simp only [change,h,if_true,zero_smul]
    exact measurable_const
  simp only [change,h,if_false]
  exact sees_coord (by simp [pairSet,h])

theorem erase (g : Fin 5) (j : Site) (s : ℝ) {f : Labels → ℝ} (hf : Measurable f)
    (hK : (∫ z, kernel j z ∂law AllMode) = 0) :
    (∫ z, weight g j z * f (change g j s 0 z) ∂law AllMode) = 0 := by
  have h := split_integral (sees_kernel j)
    ((Complex.measurable_re.comp (sees_shear g j)).mul (hf.comp (sees_zero g j s)))
  rw [hK,zero_mul] at h
  simp only [weight,mul_assoc]
  convert h using 1
  apply integral_congr_ae
  filter_upwards with z
  dsimp only [Function.comp_apply]
  ring

#print axioms split_integral
#print axioms erase
end ADM.Quantum.AntiWick.Infinite.Signal
