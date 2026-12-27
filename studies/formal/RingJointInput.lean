import Formal.RingPhysical
import Formal.RingPOVM
import Formal.RingChannel

/-!
Compress a possibly entangled measurement on all physical registers
(including the resource halves) to one on words. The map is an isometry.
The equality of Born weights holds for every phase and every effect,
before averaging either outcomes or phases.
-/
noncomputable section
namespace RingJointInput
open RingPhysical RingGram RingGraph RingStation RingImplementation RingProduct
open RingJoint RingEncoding RingFourier RingRadon RingChannel RingForest
open Matrix MeasureTheory
open scoped ComplexConjugate ComplexOrder MatrixOrder

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def embed (e : I ↪ J) : Matrix J I ℂ :=
  Matrix.of fun j i => if e i = j then 1 else 0

omit [Fintype I] in
theorem orthogonal (e : I ↪ J) : gram (embed e) = 1 := by
  ext i j
  rw [gram_apply,one_apply]
  simp [embed,eq_comm,e.injective.eq_iff]

omit [Fintype J] [DecidableEq I] in
theorem image (e : I ↪ J) (v : I → ℂ) :
    embed e *ᵥ v = ∑ i, v i • (Pi.single (e i) (1 : ℂ) : J → ℂ) := by
  funext j
  simp [embed,mulVec,dotProduct,Pi.single_apply,ite_mul,eq_comm]

variable {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    (R : RingHaar.Ring E) (X : Links E L)

abbrev Register (E L : Type) := E → Input L

def code : Matrix (Register E L) (Finset E) ℂ :=
  embed (basis R X) * RingProduct.lift (Aux L)

theorem isometry : gram (code R X) = 1 := by
  have h := fold_id (I := Finset E) (J := Aux L) 1
  simp only [one_smul,fold] at h
  rw [code,gram,conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (embed _)ᴴ,
    show (embed (basis R X))ᴴ * embed (basis R X) = 1 from orthogonal _,
    Matrix.one_mul]
  simpa only [Matrix.mul_assoc,Matrix.one_mul] using h

def phases (z : E → Circle) : Finset E → ℂ := fun s => ↑(carrier R s z)
def scalar (z : E → Circle) : ℂ :=
  (↑(coeff (Finset E)) : ℂ) * (↑(∏ i, z (R.next i)) : ℂ)

theorem vector (z : E → Circle) :
    state R X z = scalar R z • (code R X *ᵥ phases R z) := by
  have div : coeff (Finset E × Aux L) = coeff (Finset E) * coeff (Aux L) := by
    simp only [coeff,Fintype.card_prod,Nat.cast_mul,one_div,mul_inv]
    exact Real.sqrt_mul (by positivity) _
  have calc_lift (k : Finset E × Aux L) :
      (RingProduct.lift (Aux L) *ᵥ phases R z) k =
      ↑(coeff (Aux L)) * (carrier R k.1 z : ℂ) := by
    simp [RingProduct.lift,mulVec,dotProduct,ite_mul,phases]
  rw [code,← mulVec_mulVec,image,Finset.smul_sum,state]
  refine Finset.sum_congr rfl ?_
  intro k _
  rw [smul_smul,calc_lift,← independent (E := E) (L := L),div,
    show phaseProduct z (basis R X k) = occupied R k.1 z from encode _ _ _ _ _,phase]
  congr 1
  simp only [scalar,Complex.ofReal_mul,Circle.coe_mul]
  ring

omit [DecidableEq E] in
theorem scalar_norm (z : E → Circle) :
    conj (scalar R z) * scalar R z = ↑(1 / (2 : ℝ)^Fintype.card E) := by
  rw [star_square]
  simp [scalar,coeff,Fintype.card_finset,Real.sq_sqrt]

def probability (z : E → Circle) (F : Entries (Register E L)) : ℝ :=
  (star (state R X z) ⬝ᵥ Matrix.of F *ᵥ state R X z).re

omit [DecidableEq E] in
theorem evaluate (z : E → Circle) (A : Entries (Finset E)) :
    (star (phases R z) ⬝ᵥ Matrix.of A *ᵥ phases R z).re = power R z A := by
  simp only [power,dotProduct,Pi.star_apply,phases,Complex.star_def,mulVec,of_apply,
    Finset.mul_sum,mul_assoc]

theorem born (z : E → Circle) (F : Entries (Register E L)) :
    probability R X z F = RingPOVM.chance R z (pull (code R X) F) := by
  rw [probability,vector,star_smul,mulVec_smul,smul_dotProduct,dotProduct_smul,
    star_mulVec,← dotProduct_mulVec,mulVec_mulVec,mulVec_mulVec]
  have h : Matrix.of (pull (code R X) F) = (code R X)ᴴ * Matrix.of F * code R X := rfl
  rw [RingPOVM.chance,← evaluate,h,Matrix.mul_assoc]
  simp only [smul_eq_mul,Complex.star_def,← mul_assoc,scalar_norm,Complex.re_ofReal_mul]
  ring

universe u
variable {Ω : Type u} [MeasurableSpace Ω] (Q : PositiveMeasure Ω (Register E L))

def compressed (x : Ω) := pull (code R X) (RingDensity.safe Q x)

theorem complete (all : Q.value Set.univ = 1) :
    RingPOVM.Complete Q.law (compressed R X Q) := by
  refine ⟨(pull (code R X)).continuous.measurable.comp (RingDensity.measurable Q),
    (pull (code R X)).integrable_comp (RingDensity.integrable Q),
    fun x => pull_positive _ _ (RingDensity.positive Q x),?_⟩
  unfold compressed
  rw [ContinuousLinearMap.integral_comp_comm _ (RingDensity.integrable Q),
    RingDensity.total,all,pull_one,isometry]

theorem event {s : Set Ω} (hs : MeasurableSet s) (z : E → Circle) :
    (∫ x in s, probability R X z (RingDensity.safe Q x) ∂Q.law) =
    probability R X z (entries (Q.value s)) := by
  obtain ⟨P,h⟩ := power_linear R z
  simp only [born,RingPOVM.chance,h,integral_div]
  rw [P.integral_comp_comm ((pull _).integrable_comp (RingDensity.integrable Q).integrableOn),
    ContinuousLinearMap.integral_comp_comm _ (RingDensity.integrable Q).integrableOn,
    RingDensity.recover Q hs]

def score (U : Ω → Report E) (i : E) :=
  ∫ z, ∫ x, probability R X z (RingDensity.safe Q x) *
    RingCosine.cosine R ((U x).value i) i z ∂Q.law ∂RingHaar.prior E

theorem bound [Nonempty E] (many : 2 ≤ Fintype.card E) (all : Q.value Set.univ = 1)
    (U : Ω → Report E) (i : E) (m : Measurable fun x => (U x).value i) :
    score R X Q U i ≤ RingScore.optimum (Fintype.card E) := by
  simp only [score,born]
  exact RingPOVM.bound R many (complete R X Q all) i m

end RingJointInput
