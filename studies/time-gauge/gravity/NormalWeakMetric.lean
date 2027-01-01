import NormalWeakLaw

/-! # Uniform defect of the ordinary metric principal identity on bounded cylinders -/
noncomputable section
namespace ADM.Quantum.NormalField.Weak
open TorusSpace Wheeler HJ Weight Shear MeasureTheory Filter
open scoped Topology InnerProductSpace
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 210000

/-- The minimal variables of the law. -/
def field (j : ℕ) (z : Q) :=
  region.calculus.value z (smearedHalf (mode (frequencies.seq j)))

def size (z : Q) := region.calculus.value z halfDensity

/-- Chain rule on a single coordinate. The factor of two is the velocity
relative to the single contraction Γ. -/
def action (r : ℝ) (a : L) (j : ℕ) (G : ℝ → ℝ) (z : Q) :=
  2*r * region.calculus.value z (Γ a (smearedHalf (mode (frequencies.seq j)))) *
    deriv G (field j z)

def readA (j : ℕ) (z : Q) := testA j (field j z)
def readB (j : ℕ) (z : Q) := testB j (field j z)

def targetA (j : ℕ) := action (-8/3) surfaceEnergy j (testA j)
def targetB (j : ℕ) := action (-32/3) (smearedHalf fixed) j (testB j)

theorem targetA_eq (j : ℕ) (z : Q) : targetA j z = signalA j (field j z) := by
  rw [targetA,action,surfaceEnergy,half_gradient,signalA,field,rate]
  ring

theorem targetB_eq (j : ℕ) (z : Q) : targetB j z = signalB j (field j z) := by
  rw [targetB,action,half_flat,signalB,Shear.coef,mul_comm fixed]
  ring

theorem lower (j : ℕ) (z : Q) : window (size z) ≤ targetA j z + targetB j z := by
  rw [targetA_eq,targetB_eq,signalA,signalB,combined]
  exact window_mono (half_pointwise _ _)

attribute [local instance] VolumeLaw.cylinders

theorem size_measurable : Measurable size := by
  apply VolumeLaw.measurable_avg (F:=fun z => region.read z halfDensity)
  intro x
  simp only [read_halfDensity]
  exact Real.continuous_sqrt.measurable.comp (VolumeLaw.density_measurable _)

theorem field_measurable (j : ℕ) : Measurable (field j) := by
  apply VolumeLaw.measurable_avg
    (F:=fun z => region.read z (smearedHalf (mode (frequencies.seq j))))
  intro x
  simp only [smearedHalf,map_mul,Region.read_const,read_halfDensity]
  exact measurable_const.mul (Real.continuous_sqrt.measurable.comp (VolumeLaw.density_measurable _))

variable (μ : Measure Q) [IsProbabilityMeasure μ]

theorem positive : 0 < mass μ size := mass_pos μ size_measurable

theorem bound (j : ℕ) :
    mass μ size ≤ (∫ z, targetA j z ∂μ) + ∫ z, targetB j z ∂μ := by
  simp only [targetA_eq,targetB_eq]
  exact joint_bound size_measurable field_measurable
    (fun _ => .of_forall fun _ => half_pointwise _ _) j

theorem defect (C : ℝ) {ε : ℝ} (he : ε < mass μ size) :
    ∀ᶠ j in atTop, ∀ a b : ℝ, a+b ≤ C * small j →
      ε < |(∫ z, targetA j z ∂μ)-a| + |(∫ z, targetB j z ∂μ)-b| := by
  have t : Tendsto (fun j => C * small j) atTop (𝓝 0) := by
    simpa only [mul_zero] using small_limit.const_mul C
  filter_upwards [t.eventually (gt_mem_nhds (sub_pos.mpr he))] with j hj
  intro a b hab
  linarith only [bound μ j,hab,hj,le_abs_self ((∫ z, targetA j z ∂μ)-a),
    le_abs_self ((∫ z, targetB j z ∂μ)-b)]

theorem no_response (C : ℝ) :
    ¬ ∀ j, (∫ z, targetA j z ∂μ) + (∫ z, targetB j z ∂μ) ≤ C * small j := by
  intro h
  obtain ⟨j,hj⟩ := (defect μ C (positive μ)).exists
  simpa only [sub_self,abs_zero,add_zero,lt_self_iff_false] using hj _ _ (h j)

#print axioms targetA_eq
#print axioms targetB_eq
#print axioms lower
#print axioms size_measurable
#print axioms field_measurable
#print axioms positive
#print axioms bound
#print axioms defect
#print axioms no_response
end ADM.Quantum.NormalField.Weak
