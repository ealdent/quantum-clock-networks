import Formal.RingChoi

/-!
The Heisenberg action of a Choi instrument. The discarded register
is summed out before a later effect is applied. Thus continuations
may operate on genuine mixed outputs without seeing the Kraus label.
-/
noncomputable section
namespace RingChannel
open RingGram RingRadon RingChoi RingImplementation Matrix MeasureTheory
open scoped ComplexOrder MatrixOrder ComplexConjugate

universe u
variable {Ω : Type u} [MeasurableSpace Ω] {D O K : Type} [Fintype D] [Fintype O] [Fintype K]

abbrev Map (D O : Type) [Fintype D] [Fintype O] := Entries O →L[ℝ] Entries D

def Positive (L : Map D O) := ∀ V, (Matrix.of V).PosSemidef → (Matrix.of (L V)).PosSemidef

theorem pull_positive (A : Matrix O D ℂ) : Positive (pull A) :=
  fun _ h => h.conjTranspose_mul_mul_same A

omit [Fintype D] in
theorem pull_one [DecidableEq O] (A : Matrix O D ℂ) :
    pull A (entries 1) = entries (gram A) := by
  change entries (Aᴴ * (1 : Mat O) * A) = _
  rw [Matrix.mul_one]; rfl

omit [Fintype K] in
theorem chain (A : Matrix D K ℂ) (B : Matrix O D ℂ) :
    (pull A).comp (pull B) = pull (B * A) := by
  apply ContinuousLinearMap.ext
  intro V
  change entries (Aᴴ * (Bᴴ * Matrix.of V * B) * A) =
    entries ((B*A)ᴴ * Matrix.of V * (B*A))
  simp only [conjTranspose_mul,Matrix.mul_assoc]

def action (V : Entries O) : Entries (O × D) →L[ℝ] Entries D :=
  LinearMap.toContinuousLinearMap {
    toFun := fun H j k => ∑ o, ∑ p, H (o,j) (p,k) * V o p
    map_add' := by
      intro H G
      funext j k
      simp [add_mul,Finset.sum_add_distrib]
    map_smul' := by
      intro r H
      funext j k
      simp [mul_assoc,Finset.smul_sum] }

variable [DecidableEq O] [DecidableEq D] (Q : PositiveMeasure Ω (O × D))

def block (x : Ω) (i : O × D) : Matrix O D ℂ := Matrix.of fun o j => stack Q x (i,o) j

def branch (x : Ω) : Map D O := ∑ i, pull (block Q x i)

theorem positive (x : Ω) : Positive (branch Q x) := by
  intro V h
  have d : Matrix.of (branch Q x V) = ∑ i, Matrix.of (pull (block Q x i) V) := by
    ext j k
    simp only [branch,ContinuousLinearMap.sum_apply,Matrix.sum_apply,Matrix.of_apply,
      Finset.sum_apply]
  rw [d]
  exact Matrix.nonneg_iff_posSemidef.mp (Finset.sum_nonneg fun i _ =>
    (pull_positive (block Q x i) _ h).nonneg)

theorem eval (x : Ω) (V : Entries O) : branch Q x V = action V (RingDensity.safe Q x) := by
  funext j k
  have e (i) : pull (block Q x i) V j k =
      ∑ o, ∑ p, conj (stack Q x (i,o) j) * stack Q x (i,p) k * V o p := by
    change ((block Q x i)ᴴ * Matrix.of V * block Q x i) j k = _
    rw [Matrix.mul_assoc,Matrix.mul_apply]
    simp only [Matrix.mul_apply,conjTranspose_apply,Matrix.of_apply,block,starRingEnd_apply,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  simp only [branch,ContinuousLinearMap.sum_apply,Finset.sum_apply,e]
  rw [Finset.sum_comm]
  change _ = ∑ o, ∑ p, RingDensity.safe Q x (o,j) (p,k) * V o p
  apply Finset.sum_congr rfl
  intro o _
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul,entry]

theorem integrate (V : Entries O) : Integrable (fun x => branch Q x V) Q.law := by
  simp_rw [eval]
  exact (action (D := D) V).integrable_comp (RingDensity.integrable Q)

theorem event (V : Entries O) {s : Set Ω} (hs : MeasurableSet s) :
    (∫ x in s, branch Q x V ∂Q.law) = action V (entries (Q.value s)) := by
  simp_rw [eval]
  rw [(action (D := D) V).integral_comp_comm (RingDensity.integrable Q).integrableOn,
    RingDensity.recover Q hs]

theorem complete (h : TP Q) : (∫ x, branch Q x (entries 1) ∂Q.law) = entries 1 := by
  rw [← setIntegral_univ,event Q _ MeasurableSet.univ,← show marginal O D
    (entries (Q.value Set.univ)) = entries 1 from h]
  funext j k
  change (∑ o, ∑ p, Q.coord (o,j) (p,k) Set.univ * (1 : Mat O) o p) =
    ∑ o, Q.coord (o,j) (o,k) Set.univ
  simp [Matrix.one_apply]

end RingChannel
