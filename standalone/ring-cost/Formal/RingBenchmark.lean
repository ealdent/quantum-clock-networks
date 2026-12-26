import Formal.RingPairs
import Formal.RingJointLift

/-!
One unrestricted experiment on the very same occupation-basis state
as the local protocols. Its admissible scores use positive matrix
measures on the complete register space. A finite matrix family is
embedded in that definition using counting measure, including the
outcomes with zero probability on every allowed state.
-/
noncomputable section
namespace RingBenchmark
open MeasureTheory Matrix RingJointInput RingPairs RingHaar RingGraph RingRadon
open RingGram RingImplementation RingChannel RingForest RingCosine RingStation
open scoped ComplexOrder MatrixOrder

variable {D I : Type} [Fintype D] [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    (A : I → Mat D) (p : ∀ i, (A i).PosSemidef)

def finite (p : ∀ i, (A i).PosSemidef) : PositiveMeasure I D where
  coord a b := Measure.count.withDensityᵥ (fun i => A i a b)
  positive s hs := by
    classical
    have h : (Matrix.of fun a b =>
        (Measure.count.withDensityᵥ fun i => A i a b) s) =
        ∑ i, if i ∈ s then A i else 0 := by
      ext a b
      rw [of_apply,withDensityᵥ_apply Integrable.of_finite hs,← integral_indicator hs,
        integral_count,Matrix.sum_apply]
      apply Finset.sum_congr rfl
      intro i _
      by_cases m : i ∈ s <;> simp [m]
    rw [h]
    apply Matrix.nonneg_iff_posSemidef.mp
    apply Finset.sum_nonneg
    intro i _
    split
    · exact (p i).nonneg
    exact le_rfl

theorem total : (finite A p).value Set.univ = ∑ i, A i := by
  ext a b
  change (Measure.count.withDensityᵥ fun i => A i a b) Set.univ = _
  rw [withDensityᵥ_apply Integrable.of_finite MeasurableSet.univ,setIntegral_univ,
    integral_count,Matrix.sum_apply]

theorem atom (i : I) : (finite A p).value {i} = A i := by
  ext a b
  change (Measure.count.withDensityᵥ fun j => A j a b) {i} = _
  rw [withDensityᵥ_apply Integrable.of_finite (measurableSet_singleton _),integral_singleton]
  simp [Measure.real]

variable {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    (R : RingHaar.Ring E) (X : Links E L)

def switch (E L : Type) : Register E L ≃ Register E L :=
  Equiv.arrowCongr (Equiv.refl E) (reverseBit L)

def relabel (e : D ≃ D) : Entries D →L[ℝ] Entries D :=
  LinearMap.toContinuousLinearMap {
    toFun := fun V i j => V (e i) (e j)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

def chance (z : E → Circle) (F : Entries (Register E L)) :=
  (star (input R X z) ⬝ᵥ Matrix.of F *ᵥ input R X z).re

theorem changed (z : E → Circle) (F : Entries (Register E L)) :
    chance R X z F = probability R X z (relabel (switch E L) F) := by
  have v (i : Register E L) : RingPhysical.state R X z i = input R X z (switch E L i) := by
    rw [← RingPairs.expand]
    rfl
  have e (i j) : relabel (switch E L) F i j = F (switch E L i) (switch E L j) := rfl
  simp only [chance,probability,dotProduct,mulVec,Pi.star_apply,v,of_apply,e]
  congr 1
  symm
  refine Eq.trans ?_ ((switch E L).sum_comp (fun i => star (input R X z i) *
    ∑ j, F i j * input R X z j))
  apply Finset.sum_congr rfl
  intro i _
  rw [show ∑ j, F (switch E L i) (switch E L j) * input R X z (switch E L j) =
      ∑ j, F (switch E L i) j * input R X z j from
    (switch E L).sum_comp (fun j => F (switch E L i) j * input R X z j)]

universe u
variable {Ω : Type u} [MeasurableSpace Ω] (Q : PositiveMeasure Ω (Register E L))

def score (U : Ω → Report E) (i : E) :=
  ∫ z, ∫ x, chance R X z (RingDensity.safe Q x) * cosine R ((U x).value i) i z
    ∂Q.law ∂prior E

def compressed := (pull (code R X)).comp (relabel (switch E L))

theorem complete (all : Q.value Set.univ = 1) :
    RingPOVM.Complete Q.law (fun x => compressed R X (RingDensity.safe Q x)) := by
  refine ⟨(compressed R X).continuous.measurable.comp (RingDensity.measurable Q),
    (compressed R X).integrable_comp (RingDensity.integrable Q),
    ?_,?_⟩
  · intro x
    rw [compressed,ContinuousLinearMap.comp_apply]
    apply pull_positive
    exact (RingDensity.positive Q x).submatrix (switch E L)
  rw [ContinuousLinearMap.integral_comp_comm _ (RingDensity.integrable Q),RingDensity.total,all]
  have eq : relabel (switch E L) (entries 1) = entries 1 :=
    congrArg entries (submatrix_one_equiv (switch E L))
  rw [compressed,ContinuousLinearMap.comp_apply,eq,pull_one,isometry]

theorem reduction (U : Ω → Report E) :
    score R X Q U = RingPOVM.score R Q.law (fun x => compressed R X (RingDensity.safe Q x)) U := by
  funext i
  simp only [score,changed,born,RingPOVM.score,compressed,ContinuousLinearMap.comp_apply]

theorem bound [Nonempty E] (many : 2 ≤ Fintype.card E) (all : Q.value Set.univ = 1)
    (U : Ω → Report E) (i : E) (m : Measurable fun x => (U x).value i) :
    score R X Q U i ≤ RingScore.optimum (Fintype.card E) := by
  rw [reduction]
  exact RingPOVM.bound R many (complete R X Q all) i m

/-- Integration over an event reproduces the Born probability for its operator. -/
theorem event {s : Set Ω} (hs : MeasurableSet s) (z : E → Circle) :
    (∫ x in s, chance R X z (RingDensity.safe Q x) ∂Q.law) =
    chance R X z (entries (Q.value s)) := by
  obtain ⟨P,h⟩ := RingJoint.power_linear R z
  have eq (F) : chance R X z F = P (compressed R X F) / 2 ^ Fintype.card E := by
    rw [changed,born,RingPOVM.chance,h]
    rfl
  simp only [eq,integral_div]
  rw [P.integral_comp_comm ((compressed R X).integrable_comp (RingDensity.integrable Q).integrableOn),
    ContinuousLinearMap.integral_comp_comm _ (RingDensity.integrable Q).integrableOn,
    RingDensity.recover Q hs]

theorem sum [Fintype Ω] [MeasurableSingletonClass Ω] (all : Q.value Set.univ = 1)
    (U : Ω → Report E) :
    score R X Q U = ∑ j, RingJointLift.term R X (Matrix.of (relabel (switch E L)
      (entries (Q.value {j})))) (U j) := by
  have c := complete R X Q all
  funext i
  rw [reduction,RingPOVM.exchange R c i (measurable_of_finite _),
    integral_fintype _ Integrable.of_finite,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  have weight (z : E → Circle) :
      Q.law.real {j} • RingPOVM.chance R z (compressed R X (RingDensity.safe Q j)) =
      probability R X z (relabel (switch E L) (entries (Q.value {j}))) := by
    have t := event R X Q (measurableSet_singleton j) z
    rw [integral_singleton,changed,changed,born] at t
    exact t
  rw [← integral_smul]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro z
  simp only [← smul_mul_assoc,weight]
  rfl

/-- Realize any complete physical finite family in the common measurable model. -/
theorem from_family (F : I → Mat (Register E L)) (hF : ∀ i, (F i).PosSemidef)
    (all : ∑ i, F i = 1) (U : I → Report E) :
    ∃ Q : PositiveMeasure I (Register E L), Q.value Set.univ = 1 ∧
      score R X Q U = ∑ j, RingJointLift.term R X (F j) (U j) := by
  let e := switch E L
  let A (i : I) := (F i).submatrix e.symm e.symm
  have p (i : I) : (A i).PosSemidef := (hF i).submatrix _
  have ok : (finite A p).value Set.univ = 1 := by
    rw [total,← submatrix_one_equiv e.symm,← all]
    ext a b
    simp only [Matrix.sum_apply,submatrix_apply,A]
  refine ⟨finite A p,ok,?_⟩
  rw [sum R X _ ok]
  apply Finset.sum_congr rfl
  intro j _
  rw [atom]
  have eq : Matrix.of (relabel (switch E L) (entries (A j))) = F j := by
    ext a b
    change F j (e.symm (e a)) (e.symm (e b)) = _
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  rw [eq]

/-- The joint comparison ranges over all normalized positive matrix measures
    and measurable unit reports, with the physical state held fixed. -/
def joint : Set (E → ℝ) :=
  {x | ∃ (Ω : Type) (_ : MeasurableSpace Ω) (Q : PositiveMeasure Ω (Register E L))
      (U : Ω → Report E), Q.value Set.univ = 1 ∧
    (∀ i, Measurable fun w => (U w).value i) ∧ score R X Q U = x}

end RingBenchmark
