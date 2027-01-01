import LieCompressWords
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.NormNum

/-! # Exact interpolation by a Hermitian matrix on the word and test indices -/
noncomputable section
namespace ADM.Quantum.LieCompress
open Matrix
open scoped BigOperators Matrix ComplexConjugate
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 2500

variable {I E : Type} [Fintype I]

/-- The bilinear contraction uses the (u,v) block against the same (u,v)
entry of the observable. This convention agrees with a Gram matrix below. -/
def read (A : Mat I) (R : Mat (I × E)) : Mat E :=
  Matrix.of fun i j => ∑ u, ∑ v, A u v * R (u,i) (v,j)

theorem read_add (A : Mat I) (R S : Mat (I × E)) :
    read A (R+S) = read A R + read A S := by
  ext i j
  simp only [read,of_apply,add_apply,mul_add,Finset.sum_add_distrib]

theorem read_scale (A : Mat I) (r : ℝ) (R : Mat (I × E)) :
    read A (r • R) = r • read A R := by
  ext i j
  simp only [read,of_apply,smul_apply,mul_smul_comm,Finset.smul_sum]

theorem read_star (A : Mat I) (R : Mat (I × E)) :
    read A Rᴴ = (read Aᴴ R)ᴴ := by
  ext i j
  simp only [read,of_apply,conjTranspose_apply,star_sum,StarMul.star_mul,star_star]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem read_one [DecidableEq I] [DecidableEq E] (A : Mat I) :
    read A (1 : Mat (I × E)) = A.trace • (1 : Mat E) := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [read,Matrix.one_apply,Matrix.trace]
  · simp [read,Matrix.one_apply,h]

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The desired correction to a tracial channel. The empty word has zero
correction. Its prescribed compression is supplied by the channel itself. -/
structure RealData (F : List ι → Mat E) : Prop where
  empty : F [] = 0
  reverse : ∀ w, F w.reverse = (F w)ᴴ

/-- A dual basis from the vacuum column of each ordered product. -/
def dual (d : ℕ) (F : List ι → Mat E) : Mat (Tree ι d × E) :=
  Matrix.of fun u v => if v.1 = root ι d then
    ∑ w : Tree ι d, (columns ι d)⁻¹ w u.1 * F w.val u.2 v.2 else 0

theorem read_dual (d : ℕ) (F : List ι → Mat E) (w : List ι) (hw : w.length ≤ d) :
    read (word (step d) w) (dual d F) = F w := by
  let t : Tree ι d := ⟨w,(mem_words d w).mpr hw⟩
  ext i j
  simp only [read,dual,of_apply,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  change (∑ v, columns ι d v t * ∑ u : Tree ι d,
    (columns ι d)⁻¹ u v * F u.val i j) = F t.val i j
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = (∑ u : Tree ι d, ((columns ι d)⁻¹ * columns ι d) u t * F u.val i j) := by
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Matrix.mul_apply,Finset.sum_mul]
      exact Finset.sum_congr rfl fun v _ => by ring
    _ = _ := by simp [columns_invertible,Matrix.one_apply]

def hermitize (R : Mat I) : Mat I := (1/2:ℝ) • (R + Rᴴ)

omit [Fintype I] in
theorem hermitize_hermitian (R : Mat I) : (hermitize R).IsHermitian := by
  rw [IsHermitian,hermitize,conjTranspose_smul,star_trivial,conjTranspose_add,
    conjTranspose_conjTranspose,add_comm]

theorem read_hermitize (d : ℕ) {F : List ι → Mat E} (hF : RealData F)
    (w : List ι) (hw : w.length ≤ d) :
    read (word (step d) w) (hermitize (dual d F)) = F w := by
  have hr : w.reverse.length ≤ d := by simpa using hw
  rw [hermitize,read_scale,read_add,read_dual d F w hw,read_star,
    ← word_reverse (step_hermitian d) w,read_dual d F w.reverse hr,hF.reverse,
    conjTranspose_conjTranspose,← two_smul ℝ,smul_smul]
  norm_num

def shrink (F : List ι → Mat E) (x : ℝ) (w : List ι) := (x^w.length) • F w

omit [Fintype ι] [DecidableEq ι] in
theorem RealData.shrink_real {F : List ι → Mat E} (hF : RealData F) (x : ℝ) :
    RealData (shrink F x) := by
  constructor
  · simp [shrink,hF.empty]
  intro w
  rw [shrink,shrink,List.length_reverse,hF.reverse,conjTranspose_smul,star_trivial]

#print axioms read
#print axioms read_add
#print axioms read_scale
#print axioms read_star
#print axioms read_one
#print axioms RealData
#print axioms dual
#print axioms read_dual
#print axioms hermitize
#print axioms hermitize_hermitian
#print axioms read_hermitize
#print axioms shrink
#print axioms RealData.shrink_real
end ADM.Quantum.LieCompress
