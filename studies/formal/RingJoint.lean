import Formal.RingCap
import Formal.RingDensity
import Mathlib.MeasureTheory.Integral.Prod

/-!
The unrestricted benchmark. Work on the full word space. At fixed
phases a positive effect gives a nonnegative intensity. Its Haar
cosine moment is bounded by an additive budget even when the effect
has arbitrary rank. All functionals below are on real vector spaces.
-/
noncomputable section
namespace RingJoint
open RingCap RingObservation RingGram RingRun RingForest RingScore RingImplementation
open RingCosine RingHaar RingFourier RingKraus RingAffine Matrix MeasureTheory
open scoped ComplexConjugate ComplexOrder MatrixOrder

variable {E : Type} [Fintype E] [DecidableEq E] (R : RingHaar.Ring E)

def power (z : E → Circle) (A : Entries (Finset E)) : ℝ :=
  (∑ s, ∑ t, conj (carrier R s z : ℂ) * A s t * (carrier R t z : ℂ)).re

omit [DecidableEq E] in
theorem continuous : Continuous
    (fun p : (E → Circle) × Entries (Finset E) => power R p.1 p.2) := by
  unfold power carrier edge
  fun_prop

omit [DecidableEq E] in
theorem power_linear (z : E → Circle) :
    ∃ L : Entries (Finset E) →L[ℝ] ℝ, ∀ A, power R z A = L A := by
  let f : Entries (Finset E) →ₗ[ℝ] ℝ := {
    toFun := power R z
    map_add' := by
      intro A B
      simp only [power,Pi.add_apply,mul_add,add_mul,Finset.sum_add_distrib,Complex.add_re]
    map_smul' := by
      intro r A
      simp only [power,Pi.smul_apply,mul_smul_comm,smul_mul_assoc,← Finset.smul_sum,
        Complex.smul_re,RingHom.id_apply] }
  exact ⟨f.toContinuousLinearMap,fun _ => rfl⟩

theorem budget_linear (i : E) :
    ∃ L : Entries (Finset E) →L[ℝ] ℝ, ∀ A, budget (Matrix.of A) i = L A := by
  let f (A : Entries (Finset E)) := budget (Matrix.of A) i
  have h (A B : Entries (Finset E)) (t : ℝ) : f (mix t A B) = mix t (f A) (f B) := by
    have eq : Matrix.of (mix t A B) = mix t (Matrix.of A) (Matrix.of B) := rfl
    simp only [f,budget,eq,sectorWeight_mix]
    simp only [mix,smul_eq_mul,← mul_div_assoc,← add_div,Finset.mul_sum,
      ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by ring
  obtain ⟨L,d⟩ := linearize f h
  have z : f 0 = 0 := by
    have w (s : Finset E) : sectorWeight (0 : Mat (Finset E)) s = 0 := by
      simp [sectorWeight]
    change budget 0 i = _
    simp [budget,w]
  exact ⟨L.toContinuousLinearMap,fun A => (d A).trans (by rw [z,add_zero]; rfl)⟩

theorem power_one (z : E → Circle) :
    power R z (entries 1) = 2 ^ Fintype.card E := by
  have norm (s : Finset E) : conj (carrier R s z : ℂ) * (carrier R s z : ℂ) = 1 := by
    rw [star_square,Circle.norm_coe]; norm_num
  simp [power,entries,Matrix.one_apply,ite_mul,norm,Fintype.card_finset]
  exact congrArg Complex.re (show (2:ℂ)^Fintype.card E = ↑((2:ℝ)^Fintype.card E) by simp) |>.trans
    (Complex.ofReal_re _)

omit [DecidableEq E] in
theorem power_pure (z : E → Circle) (b : Finset E → ℂ) :
    power R z (entries (pureBlock b)) = ‖wave R b z‖^2 := by
  have h := congrArg Complex.re (star_square (wave R b z))
  rw [Complex.ofReal_re] at h
  rw [← h,power]
  simp only [entries,pure_apply,wave,map_sum,map_mul,Finset.sum_mul,Finset.mul_sum]
  congr 1
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro t _
  ring

omit [DecidableEq E] in
theorem refine (F : Mat (Finset E)) (z : E → Circle) :
    power R z (entries (gram F)) = ∑ j, ‖wave R (fun k => F j k) z‖^2 := by
  obtain ⟨L,d⟩ := power_linear R z
  have eq : entries (gram F) = ∑ j, entries (pureBlock (fun k => F j k)) := by
    rw [← refine_rows]
    funext s t
    simp only [entries,Matrix.sum_apply,Finset.sum_apply]
  simp only [← power_pure,d,eq,map_sum]

omit [DecidableEq E] in
theorem nonnegative {A : Entries (Finset E)} (ok : (Matrix.of A).PosSemidef) (z : E → Circle) :
    0 ≤ power R z A := by
  obtain ⟨F,h⟩ := RingGram.factor ok
  rw [show A = entries (gram F) from congrArg entries h,refine]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem fixed [Nonempty E] {A : Entries (Finset E)} (ok : (Matrix.of A).PosSemidef)
    (U : Report E) (i : E) :
    (∫ z, power R z A * cosine R (U.value i) i z ∂prior E) / 2 ^ Fintype.card E ≤
      budget (Matrix.of A) i := by
  obtain ⟨F,h⟩ := RingGram.factor ok
  let f j k := F j k
  have d (j) : Integrable (fun z => ‖wave R (f j) z‖^2 * cosine R (U.value i) i z) (prior E) := by
    have c : Continuous (fun z => ‖wave R (f j) z‖^2 * cosine R (U.value i) i z) := by
      unfold wave carrier cosine edge
      fun_prop
    exact c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have b := congrFun (budget_sum (fun j => pureBlock (f j))) i
  rw [Finset.sum_apply,show (∑ j, pureBlock (f j)) = gram F from refine_rows F] at b
  have p (z) : power R z A = ∑ j, ‖wave R (f j) z‖^2 := by
    rw [show A = entries (gram F) from congrArg entries h,refine]
  simp_rw [p,Finset.sum_mul]
  rw [integral_finset_sum _ (fun j _ => d j),Finset.sum_div,h,← b]
  exact Finset.sum_le_sum fun j _ => bound R (f j) U i

end RingJoint
