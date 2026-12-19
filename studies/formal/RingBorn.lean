import Formal.RingRun

/-!
The probability of an unrefined product effect is a quadratic form in
the phase-encoded signal. Summation through one site's complete local
split commutes with both compression and the cosine score integral.
-/
noncomputable section
namespace RingBorn
open RingObservation RingAffine RingGram RingForest RingCosine RingFourier
open RingHaar RingTrace RingProduct RingRun MeasureTheory Matrix
open scoped ComplexConjugate ComplexOrder MatrixOrder

variable {I E J K : Type} [Fintype I] [Fintype E] [DecidableEq E] [Fintype J]
    (e : Basis E J K) (R : RingHaar.Ring E) {M : States E K} {a : E}
    {N : I → States E K}

theorem joint_sum (same : ∀ i, Change a M (N i)) (sum : ∑ i, N i a = M a) :
    ∑ i, joint (N i) = joint M := by
  ext x y
  let d := ∏ j ∈ Finset.univ.erase a, M j (x j) (y j)
  have f (i : I) : joint (N i) x y = d * N i a (x a) (y a) := by
    rw [joint,of_apply,← Finset.prod_erase_mul _ _ (Finset.mem_univ a)]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    rw [same i j (Finset.mem_erase.mp hj).1]
  rw [Matrix.sum_apply]
  simp only [f,← Finset.mul_sum,← Matrix.sum_apply,sum]
  exact Finset.prod_erase_mul _ _ (Finset.mem_univ a)

theorem reduced_sum (same : ∀ i, Change a M (N i)) (sum : ∑ i, N i a = M a) :
    ∑ i, reduce e (N i) = reduce e M := by
  have d : ∑ i, (joint (N i)).submatrix e e = (joint M).submatrix e e := by
    ext x y
    rw [Matrix.sum_apply]
    simp only [submatrix_apply]
    rw [← Matrix.sum_apply,joint_sum same sum]
  simp only [reduce,fold,← Matrix.sum_mul,← Matrix.mul_sum,d]

def intensity (M : States E K) (z : E → Circle) : ℝ :=
  (∑ s, ∑ t, conj (carrier R s z : ℂ) * reduce e M s t * (carrier R t z : ℂ)).re

def pay (M : States E K) (U : Report E) (j : E) :=
  (∫ z, intensity e R M z * cosine R (U.value j) j z ∂prior E) / 2 ^ Fintype.card E

theorem row_power (v : Rows E K) (z : E → Circle) :
    intensity e R (RingObservation.rank v) z = ‖wave R (signal e v) z‖^2 := by
  have h := congrArg Complex.re (star_square (wave R (signal e v) z))
  rw [Complex.ofReal_re] at h
  rw [← h,intensity]
  unfold RingObservation.rank
  rw [reduce_pure]
  simp only [signal,pure_apply,wave,map_sum,map_mul,Finset.sum_mul,Finset.mul_sum]
  congr 1
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro t _
  ring

theorem row_pay (v : Rows E K) (U : Report E) :
    pay e R (RingObservation.rank v) U = contribution R (signal e v) U := by
  funext j
  simp only [pay,row_power,contribution]

theorem intensity_sum (same : ∀ i, Change a M (N i)) (sum : ∑ i, N i a = M a)
    (z : E → Circle) : ∑ i, intensity e R (N i) z = intensity e R M z := by
  simp only [intensity,← Complex.re_sum]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  rw [← Finset.sum_mul,← Finset.mul_sum,← Matrix.sum_apply,reduced_sum e same sum]

theorem integrable (M : States E K) (U : Report E) (j : E) :
    Integrable (fun z => intensity e R M z * cosine R (U.value j) j z) (prior E) := by
  have ct : Continuous (fun z => intensity e R M z * cosine R (U.value j) j z) := by
    unfold intensity carrier cosine edge
    fun_prop
  exact ct.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem pay_sum (same : ∀ i, Change a M (N i)) (sum : ∑ i, N i a = M a)
    (U : Report E) : ∑ i, pay e R (N i) U = pay e R M U := by
  funext j
  simp only [Finset.sum_apply,pay,← Finset.sum_div]
  rw [← integral_finset_sum _ (fun i _ => integrable e R (N i) U j)]
  simp only [← Finset.sum_mul,intensity_sum e R same sum]

end RingBorn
