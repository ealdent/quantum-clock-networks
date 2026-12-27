import Formal.RingEncoding
import Formal.RingDevice

/-!
A state vector and actual product matrices. Both qubits at a site
pick up the same phase for each excitation. The second qubit has
been relabeled by complement. Acting with the accumulated matrices
and summing squared moduli over *all* memory outputs gives the
probability used in the instrument semantics, before phase averaging.
-/
noncomputable section
namespace RingPhysical
open RingObservation RingGram RingRun RingDevice RingEncoding RingTensor
open RingStation RingGraph RingProduct RingBorn RingForest RingCosine RingHaar
open MeasureTheory Matrix
open scoped ComplexConjugate

variable {E K J L : Type} [Fintype E] [DecidableEq E] [Fintype K] [Fintype J]
    [Fintype L] [DecidableEq L] (R : RingHaar.Ring E) (X : Links E L)

def excitations (k : Input L) := k.1.1.val + (1 - k.1.2.val)

def phaseProduct (z : E → Circle) (f : E → Input L) :=
  ∏ i, z i ^ excitations (f i)

omit [Fintype L] [DecidableEq L] in
theorem encode (z : E → Circle) (s : Finset E) (u : Aux L) :
    phaseProduct z (atSite R X s u) = occupied R s z := by
  have a (i : E) : z i ^ excitations (atSite R X s u i) =
      (if i ∈ s then z i else 1) * (if R.next.symm i ∈ s then 1 else z i) := by
    by_cases k : i ∈ s <;> by_cases h : R.next.symm i ∈ s <;>
      simp [excitations,atSite,value,k,h,_root_.sq]
  have b := Equiv.prod_comp R.next (fun i => if R.next.symm i ∈ s then (1 : Circle) else z i)
  simp only [Equiv.symm_apply_apply] at b
  rw [phaseProduct]
  simp only [a,Finset.prod_mul_distrib,← b]
  rw [← Finset.prod_mul_distrib,occupied]
  exact Finset.prod_congr rfl fun i _ => by by_cases h : i ∈ s <;> simp [h]

omit [DecidableEq E] in
theorem independent :
    coeff (Finset E × Aux L) = (∏ _ : E, coeff Bit) * ∏ _ : L, coeff Bit := by
  have c : coeff Bit ^ 2 = 1 / 2 := by
    rw [coeff,Real.sq_sqrt (by positivity)]
    simp [Bit]
  have d : (coeff (Finset E × Aux L))^2 =
      ((∏ _ : E, coeff Bit) * ∏ _ : L, coeff Bit)^2 := by
    rw [coeff,Real.sq_sqrt (by positivity),mul_pow,Finset.prod_const,Finset.prod_const,
      Finset.card_univ,Finset.card_univ,← pow_mul,← pow_mul,mul_comm _ 2,
      mul_comm (Fintype.card L) 2,pow_mul,pow_mul,c]
    simp [Aux,Bit,one_div,mul_comm]
  apply (sq_eq_sq₀ _ _).mp d <;> unfold coeff <;> positivity

/-- Tensor expansion of the balanced probes and assisting pairs.
    The measurement basis includes the locally padded registers. -/
def state (z : E → Circle) : (E → Input L) → ℂ :=
  ∑ k : Finset E × Aux L,
    (↑((∏ _ : E, coeff Bit) * ∏ _ : L, coeff Bit) * (phaseProduct z (basis R X k) : ℂ)) •
      (Pi.single (basis R X k) (1 : ℂ) : (E → Input L) → ℂ)

def row (A : E → Mat K) (out : E → K) : Rows E K := fun i => A i (out i)

theorem component (A : E → Mat (Input L)) (z : E → Circle) (out : E → Input L) :
    (joint A *ᵥ state R X z) out = click R X (row A out) z := by
  have eq (k : Finset E × Aux L) : phaseProduct z (basis R X k) = occupied R k.1 z := encode _ _ _ _ _
  simp only [state,mulVec_sum,mulVec_smul,mulVec_single_one,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul,eq,← independent (E := E) (L := L),click,Finset.mul_sum,mul_assoc]
  rfl

theorem sum_rows (A : E → Mat K) :
    ∑ out, joint (RingObservation.rank (row A out)) = joint (effects A) := by
  unfold effects
  rw [joint_gram,← RingKraus.refine_rows]
  apply Finset.sum_congr rfl
  intro out _
  ext s t
  simp only [joint,of_apply,pure_apply,RingObservation.rank,row,map_prod,Finset.prod_mul_distrib]

theorem reduce_rows (e : Basis E J K) (A : E → Mat K) :
    ∑ out, reduce e (RingObservation.rank (row A out)) = reduce e (effects A) := by
  have d : ∑ out, (joint (RingObservation.rank (row A out))).submatrix e e =
      (joint (effects A)).submatrix e e := by
    ext s t
    rw [Matrix.sum_apply]
    simp only [submatrix_apply,← Matrix.sum_apply,sum_rows]
  simp only [reduce,fold,← Matrix.sum_mul,← Matrix.mul_sum,d]

theorem probabilities (e : Basis E J K) (A : E → Mat K) (z : E → Circle) :
    ∑ out, chance R e (RingObservation.rank (row A out)) z =
      chance R e (effects A) z := by
  simp only [chance,intensity,← Finset.sum_div,← Complex.re_sum]
  congr 2
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  rw [← Finset.sum_mul,← Finset.mul_sum,← Matrix.sum_apply,reduce_rows]

def probability (A : E → Mat (Input L)) (z : E → Circle) :=
  ∑ out, ‖(joint A *ᵥ state R X z) out‖^2

theorem born (A : E → Mat (Input L)) (z : E → Circle) :
    probability R X A z = chance R (basis R X) (effects A) z := by
  simp only [probability,component,RingEncoding.born,probabilities]

omit [DecidableEq E] [Fintype K] in
theorem joint_identity [DecidableEq K] : joint (identity E K) = 1 := by
  ext i j
  by_cases h : i = j
  · subst j; simp [joint,identity]
  rw [Matrix.one_apply_ne h]
  obtain ⟨a,ne⟩ := Function.ne_iff.mp h
  exact Finset.prod_eq_zero (Finset.mem_univ a) (Matrix.one_apply_ne ne)

theorem normalized (z : E → Circle) : ∑ f, ‖state R X z f‖^2 = 1 := by
  have a : effects (identity E (Input L)) = identity E (Input L) := by
    funext i; simp [effects,identity,gram]
  have b := born R X (identity E _) z
  rwa [probability,joint_identity,one_mulVec,a,RingEncoding.full] at b

theorem terminal (A : E → Mat (Input L)) (U : Report E) (i : E) :
    pay (basis R X) R (effects A) U i =
    ∫ z, probability R X A z * cosine R (U.value i) i z ∂prior E := by
  simp only [born,expectation]

end RingPhysical
