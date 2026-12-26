import Formal.RingMemory
import Formal.RingPOVM
import Formal.RingEncoding

/-!
The actual probability mass of a record under the sensing prior.
It bounds each absolute payoff and is conserved through local steps.
This gives a direct tail estimate for protocols with no time bound.
-/
noncomputable section
namespace RingMass
open MeasureTheory RingObservation RingGram RingRun RingAffine RingMemory
open RingProduct RingImplementation RingTrace RingEncoding RingCosine RingForest
open RingHaar RingBorn Matrix
open scoped ComplexConjugate

universe u
variable {E K J : Type} [Fintype E] [DecidableEq E] [Fintype J]
    (e : Basis E J K) (R : RingHaar.Ring E) {M N : States E K}

def weight (M : States E K) := ∫ z, chance R e M z ∂prior E

theorem smooth (M : States E K) : Integrable (chance R e M) (prior E) := by
  have d : Continuous (chance R e M) := by
    unfold chance intensity RingFourier.carrier edge
    fun_prop
  exact d.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem link (M : States E K) (z : E → Circle) :
    chance R e M z = RingPOVM.chance R z (entries (reduce e M)) := rfl

/-- Integrate a phase test against the unnormalized distribution at
    a record. The constant test one gives the actual probability. -/
def tested (f : (E → Circle) → ℝ) (M : States E K) :=
  ∫ z, chance R e M z * f z ∂prior E

theorem separate {f : (E → Circle) → ℝ} (hf : Continuous f) :
    Separate (tested e R f) := by
  have int (B : States E K) :
      Integrable (fun z => chance R e B z * f z) (prior E) := by
    have d : Continuous fun z => chance R e B z * f z := by
      unfold chance intensity RingFourier.carrier edge
      fun_prop
    exact d.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  intro i M N h t
  have red : reduce e (mix t M N) = mix t (reduce e M) (reduce e N) :=
    reduce_separate e (Function.Embedding.refl E) i M N h t
  have d (z : E → Circle) :
      chance R e (mix t M N) z = (1-t) * chance R e M z + t * chance R e N z := by
    obtain ⟨L,q⟩ := RingJoint.power_linear R z
    have u : entries (reduce e (mix t M N)) =
        mix t (entries (reduce e M)) (entries (reduce e N)) := by rw [red]; rfl
    simp only [link,u,RingPOVM.chance,q]
    simp only [mix,map_add,map_smul,smul_eq_mul]
    ring
  simp only [tested,d,add_mul,mul_assoc]
  simp only [mix,smul_eq_mul]
  rw [integral_add ((int M).const_mul _) ((int N).const_mul _),
    integral_const_mul,integral_const_mul]

theorem zero (f : (E → Circle) → ℝ) (a : E) (h : M a = 0) : tested e R f M = 0 := by
  have z : joint M = 0 := by
    ext i j
    exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp [h])
  simp [tested,chance,intensity,reduce,z,fold]

variable [Fintype K]
theorem nonneg (ok : RingTrace.Positive M) : 0 ≤ weight e R M :=
  integral_nonneg (nonnegative R e ok)

theorem stop (ok : RingTrace.Positive M) (U : Report E) (i : E) :
    |pay e R M U i| ≤ weight e R M := by
  rw [expectation]
  apply abs_integral_le_integral_abs.trans
  have int := (RingBorn.integrable e R M U i).div_const ((2:ℝ)^Fintype.card E)
  simp only [← div_mul_eq_mul_div] at int
  apply integral_mono int.abs (smooth e R M)
  intro z
  change |chance R e M z * cosine R (U.value i) i z| ≤ chance R e M z
  rw [abs_mul,abs_of_nonneg (nonnegative R e ok _)]
  apply mul_le_of_le_one_right (nonnegative R e ok _)
  unfold cosine
  exact (Complex.abs_re_le_norm _).trans (by
    rw [RCLike.norm_conj,norm_mul,U.unit,Circle.norm_coe,one_mul])

omit [Fintype K] in
theorem root [Nonempty J] [DecidableEq J] [DecidableEq K] :
    weight e R (identity E K) = 1 := by simp [weight,RingEncoding.full]

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    {O : Type} [Fintype O] [DecidableEq O] (A : Lab E K) (a : E)
    (F : Family μ (A a).space O)

theorem conserve_test {f : (E → Circle) → ℝ} (hf : Continuous f) :
    Integrable (fun w => tested e R f (effects (advance A a F w))) μ ∧
    (∫ w, tested e R f (effects (advance A a F w)) ∂μ) = tested e R f (effects A) := by
  obtain ⟨L,c,d⟩ := separate_at _ (separate e R hf) (effects A) a
  have cz : c = 0 := by
    have z := d (Function.update (effects A) a 0) (fun _ hj => Function.update_of_ne hj _ _)
    rw [zero e R f a (Function.update_self _ _ _),Function.update_self,map_zero,zero_add] at z
    exact z.symm
  let ofL : Entries K →ₗ[ℝ] Mat K := {
    toFun := Matrix.of
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  let C := (L.comp ofL).toContinuousLinearMap
  have eq (B : States E K) (ok : Change a (effects A) B) :
      tested e R f B = C (entries (B a)) := by rw [d B ok,cz,add_zero]; rfl
  simp_rw [fun w => eq _ (passive A a F w)]
  rw [C.integral_comp_comm (RingMemory.integrable A a F),restore,eq _ (fun _ _ => rfl)]
  exact ⟨C.integrable_comp (RingMemory.integrable A a F),rfl⟩

theorem conservation :
    Integrable (fun w => weight e R (effects (advance A a F w))) μ ∧
    (∫ w, weight e R (effects (advance A a F w)) ∂μ) = weight e R (effects A) := by
  simpa only [tested,mul_one,weight] using
    conserve_test e R A a F (f := fun _ => (1:ℝ)) continuous_const

end RingMass
