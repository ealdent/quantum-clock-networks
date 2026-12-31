import SignalInfo.Extension.Integral

noncomputable section
namespace SignalRead.Extension
open SignalRead.GMT Filter Topology SignalInfo.BlockDomination
open SignalInfo SignalLab Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {n : ℕ} {E : Type} [Fintype E] [DecidableEq E]

def score (X Y Z : CMat E) (t : ℝ) :=
  2 * ((Z * X).trace.re - (Z * Y).trace.re) -
    ((1-t) * (Z * Zᴴ * Y).trace.re + t * (Zᴴ * Z * X).trace.re)

def form (x y t : ℝ) (p a : ℂ) :=
  2 * (x-y) * cross p a - den x y t * ‖a‖^2

omit [DecidableEq E] in
theorem colCross (P A : CMat E) (i : E) :
    ((Pᴴ * A) i i).re = ∑ j, cross (P j i) (A j i) := by
  simp only [Matrix.mul_apply,Complex.re_sum,conjTranspose_apply,cross]
  exact sum_congr rfl fun j _ => by rw [mul_comm]

theorem expandScore (U V : Frame E) (x y : E → ℝ) (Z : CMat E) (t : ℝ) :
    let A := V.valᴴ * Z * U.val
    let P := V.valᴴ * U.val
    score (inBasis U x) (inBasis V y) Z t =
      ∑ i, ∑ j, form (x i) (y j) t (P j i) (A j i) := by
  intro A P
  have z1 : U.valᴴ * Z * U.val = Pᴴ * A := by
    unfold P A
    rw [conjTranspose_mul,conjTranspose_conjTranspose]
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc _ V.val V.valᴴ,right,Matrix.mul_one]
  have z2 : V.valᴴ * Z * V.val = A * Pᴴ := by
    unfold P A
    rw [conjTranspose_mul,conjTranspose_conjTranspose]
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc _ U.val U.valᴴ,right,Matrix.mul_one]
  have z3 : U.valᴴ * (Zᴴ * Z) * U.val = Aᴴ * A := by
    unfold A
    rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose]
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc _ V.val V.valᴴ,right,Matrix.mul_one]
  have z4 : V.valᴴ * (Z * Zᴴ) * V.val = A * Aᴴ := by
    unfold A
    rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose]
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc _ U.val U.valᴴ,right,Matrix.mul_one]
  have f (a b c : ℝ) (z w : ℂ) :
      form a b c z w = 2 * (cross z w * a - cross z w * b) -
        ((1-c) * (‖w‖^2*b) + c * (‖w‖^2*a)) := by unfold form den;ring
  rw [score,inBasis,inBasis,pin,pin,pin,pin,z1,z2,z3,z4]
  simp only [colCross,cross_diag,cross_self,Finset.sum_mul,f,sum_sub_distrib,
    sum_add_distrib,← Finset.mul_sum]
  rw [sum_comm (f := fun i j => cross (P j i) (A j i) * y j),
    sum_comm (f := fun i j => ‖A j i‖ ^ 2 * y j)]

def quadraticCost (U V : Frame E) (x y : E → ℝ) (t : ℝ) :=
  ∑ i, ∑ j, ‖(V.valᴴ * U.val) j i‖^2 * rate (x i) (y j) t

theorem scoreBound (U V : Frame E) {x y : E → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hy : ∀ j, 0 ≤ y j) (t : ℝ) (ht : t ∈ Set.Ioo (0:ℝ) 1) (Z : CMat E) :
    score (inBasis U x) (inBasis V y) Z t ≤ quadraticCost U V x y t := by
  rw [expandScore]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => square_bound (hx i) (hy j) ht _ _

theorem scoreHit (U V : Frame E) {x y : E → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hy : ∀ j, 0 ≤ y j) (t : ℝ) (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    ∃ Z, score (inBasis U x) (inBasis V y) Z t = quadraticCost U V x y t := by
  let P := V.valᴴ * U.val
  let A : CMat E := Matrix.of fun j i =>
    ((x i - y j) / den (x i) (y j) t : ℝ) • P j i
  refine ⟨V.val * A * U.valᴴ,?_⟩
  have e : V.valᴴ * (V.val * A * U.valᴴ) * U.val = A := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,left,Matrix.one_mul,Matrix.mul_assoc,left,Matrix.mul_one]
  rw [expandScore,e]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  let z := (x i - y j) / den (x i) (y j) t
  have b : cross (P j i) (z • P j i) = z * ‖P j i‖^2 := by
    rw [cross,smul_mul_assoc,Complex.smul_re,smul_eq_mul,← cross_self]
    rfl
  change form _ _ t (P j i) (z • P j i) = ‖P j i‖^2 * _
  rw [form,b,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  have h : 2*(x i-y j)*z - den (x i) (y j) t*z^2 = rate (x i) (y j) t :=
    hit (hx i) (hy j) ht
  rw [← h]
  ring

end SignalRead.Extension
