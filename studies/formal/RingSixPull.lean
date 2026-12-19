import Formal.RingRealize
import Formal.RingProduct

/-!
Pulling back a product resolution. The unbounded inverse of the
square root disappears before taking any limits. Each *local*
row coefficient used later has modulus at most one.
-/
noncomputable section
namespace RingSix
open RingGram RingProduct RingRealize Matrix
open scoped ComplexConjugate ComplexOrder MatrixOrder

variable {E I L : Type} [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I] [Fintype L]

section General

theorem same_support (A B : Mat I) {U : Matrix L I ℂ} (p : gram U = gram A)
    (h : A * B * A = A) : U * B * A = U := by
  let Q := 1 - B * A
  have z : A * Q = 0 := by
    unfold Q
    rw [Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,h,sub_self]
  have d : U * Q = 0 := by
    apply Matrix.conjTranspose_mul_self_eq_zero.mp
    rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Uᴴ]
    change Qᴴ * (gram U * Q) = 0
    rw [p,gram,Matrix.mul_assoc,z,Matrix.mul_zero,Matrix.mul_zero]
  unfold Q at d
  rw [Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,sub_eq_zero] at d
  exact d.symm

theorem support_bound (A B : Mat I) {U : Matrix L I ℂ} (p : gram U = gram A)
    (h : A * B * A = A) (q : (A*B).IsHermitian) (l : L) (i : I) : ‖(U*B) l i‖ ≤ 1 := by
  let P := A * B
  have k : P * P = P := by unfold P; rw [← Matrix.mul_assoc,h]
  have g : gram (U*B) = P := by
    rw [gram,conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Uᴴ]
    change Bᴴ * (gram U * B) = P
    rw [p,gram,← Matrix.mul_assoc,← Matrix.mul_assoc,← conjTranspose_mul,q.eq,h]
  have f : gram (1-P) = 1-P := by
    have w : Pᴴ = P := q.eq
    rw [gram,conjTranspose_sub,conjTranspose_one,w,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,
      Matrix.mul_one,k,sub_self,sub_zero]
  have m := diag_pos (posSemidef_conjTranspose_mul_self (1-P)) i
  change 0 ≤ (gram (1-P) i i).re at m
  rw [f,Matrix.sub_apply,Matrix.one_apply_eq,Complex.sub_re,Complex.one_re,← g,gram_diag] at m
  have a := Finset.single_le_sum (s := Finset.univ) (f := fun l => ‖(U*B) l i‖^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ l)
  nlinarith

omit [DecidableEq I] in
theorem joint_mul (A B : E → Mat I) :
    joint A * joint B = joint (fun i => A i * B i) := by
  ext x y
  simp only [joint,Matrix.mul_apply,Matrix.of_apply,← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i j => A i (x i) j * B i j (y i))).symm

omit [DecidableEq I] [DecidableEq E] [Fintype I] in
theorem joint_herm {A : E → Mat I} (p : ∀ i, (A i).IsHermitian) :
    (joint A).IsHermitian := by
  change (joint A)ᴴ = joint A
  ext x y
  change conj (∏ i, A i (y i) (x i)) = ∏ i, A i (x i) (y i)
  rw [map_prod]
  exact Finset.prod_congr rfl fun i _ => (p i).apply _ _

end General

abbrev Local (E I k : Type*) := E → I → k

def bundle {k : Type*} [CommMonoid k] (v : Local E I k) (x : E → I) := ∏ i, v i (x i)
def family (v : L → Local E I ℂ) : Matrix L (E → I) ℂ := Matrix.of (fun l => bundle (v l))

omit [DecidableEq I] [Fintype L] in
theorem family_mul (v : L → Local E I ℂ) (B : E → Mat I) :
    family v * joint B = family (fun l i => v l i ᵥ* B i) := by
  ext l y
  simp only [family,joint,bundle,of_apply,Matrix.mul_apply,vecMul,dotProduct,← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i j => v l i j * B i j (y i))).symm

def weight {k : Type*} [CommMonoid k] (i : E) (c : k) (j : E) : k := if i = j then c else 1

theorem weight_prod {k : Type*} [CommMonoid k] (i : E) (c : k) :
    ∏ j, weight i c j = c := by simp [weight]

omit [DecidableEq I] in
theorem local_bound [Nonempty E] [Nonempty I] (v : Local E I ℂ) (p : ∀ x, ‖bundle v x‖ ≤ 1) :
    ∃ u : Local E I ℂ, (∀ i j, ‖u i j‖ ≤ 1) ∧ bundle u = bundle v := by
  choose m _ k using fun i => Finset.exists_max_image Finset.univ (fun j => ‖v i j‖) Finset.univ_nonempty
  by_cases z : ∃ i, v i (m i) = 0
  · obtain ⟨i,h⟩ := z
    refine ⟨0,fun _ _ => by simp,funext fun x => ?_⟩
    have d := k i (x i) (Finset.mem_univ _)
    rw [h,norm_zero,norm_le_zero_iff] at d
    exact (Finset.prod_eq_zero (Finset.mem_univ i) rfl).trans
      (Finset.prod_eq_zero (Finset.mem_univ i) d).symm
  push Not at z
  let a := Classical.arbitrary E
  refine ⟨fun i j => weight a (bundle v m) i * (v i j / v i (m i)),?_,?_⟩
  · intro i j
    rw [norm_mul,norm_div]
    have h : ‖weight a (bundle v m) i‖ ≤ 1 := by unfold weight; split; exact p m; simp
    exact mul_le_one₀ h (by positivity)
      ((div_le_one (norm_pos_iff.mpr (z _))).mpr (k i j (Finset.mem_univ _)))
  funext x
  have n : bundle v m ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => z i)
  simp only [bundle,Finset.prod_mul_distrib,weight_prod,Finset.prod_div_distrib]
  exact mul_div_cancel₀ _ n

set_option maxHeartbeats 600000 in
/-- A resolution by products is also a bounded family of product row
    combinations on the original local Gram factors. -/
theorem pull [Nonempty E] [Nonempty I] (A : E → Mat I) (v : L → Local E I ℂ)
    (p : gram (family v) = gram (joint A)) :
    ∃ t : L → Local E I ℂ, (∀ l i j, ‖t l i j‖ ≤ 1) ∧ family t * joint A = family v := by
  let B i := inverse (A i)
  have h : joint A * joint B * joint A = joint A := by
    rw [joint_mul,joint_mul]
    simp only [B,supported]
  have q : (joint A * joint B).IsHermitian := by rw [joint_mul]; exact joint_herm (fun _ => projection _)
  have b := support_bound _ _ p h q
  have w := same_support _ _ p h
  rw [family_mul] at w
  rw [family_mul] at b
  choose t a f using fun l => local_bound (fun i => v l i ᵥ* B i) (b l)
  exact ⟨t,a,by rw [show family t = family (fun l i => v l i ᵥ* B i) from Matrix.ext fun l i =>
    congrFun (f l) i,w]⟩

end RingSix
