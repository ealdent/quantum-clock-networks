import Formal.RingGram

/-!
Compression of any finite product of local effects to a set of
orthonormal input columns with a fixed private state. The auxiliary
column index enumerates the computational strings of all internal
Bell pairs. The same calculation handles a single station (Unit).
-/
noncomputable section
namespace RingProduct
open Matrix RingGram
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {P K I J : Type*} [Fintype P] [DecidableEq P] [Fintype K] [Fintype I] [Fintype J]

def joint (M : P → Mat K) : Mat (P → K) :=
  Matrix.of fun x y => ∏ p, M p (x p) (y p)

theorem joint_gram (A : P → Mat K) :
    joint (fun p => gram (A p)) = gram (joint A) := by
  ext x y
  simp only [joint,of_apply,gram_apply,map_prod,← Finset.prod_mul_distrib]
  exact Fintype.prod_sum (fun p k => conj (A p k (x p)) * A p k (y p))

theorem joint_trace (M : P → Mat K) : (joint M).trace = ∏ p, (M p).trace := by
  simp only [trace,diag_apply,joint,of_apply]
  exact (Fintype.prod_sum (fun p k => M p k k)).symm

theorem joint_ok {M : P → Mat K} (ok : ∀ p, BlockOK (M p)) : BlockOK (joint M) := by
  choose A h using fun p => factor (ok p).positive
  have ps : (joint M).PosSemidef := by
    rw [show M = (fun p => gram (A p)) from funext h, joint_gram]
    exact posSemidef_conjTranspose_mul_self _
  refine ⟨ps,?_⟩
  have real (p) : (M p).trace = (↑(M p).trace.re : ℂ) := by
    exact Complex.ext rfl (Complex.nonneg_iff.mp (ok p).positive.trace_nonneg).2.symm
  rw [joint_trace]
  have eq : (∏ p, (M p).trace) = ↑(∏ p, (M p).trace.re) := by
    rw [Complex.ofReal_prod]
    exact Finset.prod_congr rfl fun p _ => real p
  rw [eq,Complex.ofReal_re]
  exact Finset.prod_le_one (fun p _ => (Complex.nonneg_iff.mp
    (ok p).positive.trace_nonneg).1) (fun p _ => (ok p).bound)

/-- Compress first to the chosen basis pairs (x,j), then contract the
same normalized auxiliary vector on the bra and ket sides. -/
def coeff (J : Type*) [Fintype J] := Real.sqrt (1 / (Fintype.card J : ℝ))

theorem coeff_normal (J : Type*) [Fintype J] [Nonempty J] :
    (Fintype.card J : ℝ) * (coeff J)^2 = 1 := by
  rw [coeff,Real.sq_sqrt (by positivity)]
  exact mul_one_div_cancel (by positivity)

def lift [DecidableEq I] (J : Type*) [Fintype J] : Matrix (I × J) I ℂ :=
  Matrix.of fun p i => if p.1 = i then ↑(coeff J) else 0

variable [DecidableEq I]

def fold (M : Mat (I × J)) := (lift J)ᴴ * M * lift J

omit [DecidableEq P] [Fintype P] in
theorem sum_lift (i : I) (f : I × J → ℂ) :
    (∑ x, f x * lift (I := I) J x i) = (↑(coeff J) : ℂ) * ∑ j, f (i,j) := by
  rw [Fintype.sum_prod_type,Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
    (by intro a _ h; simp [lift,h])]
  simp only [lift,of_apply,if_true,← Finset.sum_mul]
  exact mul_comm _ _

theorem fold_entry (M : Mat (I × J)) (x y : I) :
    fold M x y = (↑(coeff J) : ℂ)^2 * (∑ i, ∑ j, M (x,i) (y,j)) := by
  have h (i : I × J) : ((lift (I := I) J)ᴴ * M) x i =
      (↑(coeff J) : ℂ) * ∑ j, M (x,j) i := by
    rw [Matrix.mul_apply]
    refine Eq.trans ?_ (sum_lift x (fun t => M t i))
    apply Finset.sum_congr rfl
    intro t _
    rw [conjTranspose_apply,mul_comm]
    by_cases hit : t.1 = x <;> simp [lift,hit]
  rw [fold,Matrix.mul_apply,sum_lift]
  simp only [h,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem fold_gram (A : Mat (I × J)) :
    fold (gram A) = gram (A * lift J) := by
  simp only [fold,gram,conjTranspose_mul,Matrix.mul_assoc]

theorem lifted_row (A : Mat (I × J)) (x : I × J) (i : I) :
    (A * lift (I := I) J) x i = (↑(coeff J) : ℂ) * ∑ j, A x (i,j) := by
  rw [Matrix.mul_apply]
  exact sum_lift i (fun t => A x t)

theorem lift_mass [Nonempty J] (A : Mat (I × J)) : total (A * lift J) ≤ total A := by
  apply Finset.sum_le_sum
  intro x _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_le_sum
  intro i _
  rw [lifted_row,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  have le := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le Finset.univ (fun j => A x (i,j))) 2
  have c := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : J => (1:ℝ))
    (fun j => ‖A x (i,j)‖)
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at c
  exact (mul_le_mul_of_nonneg_left (le.trans c) (sq_nonneg (coeff J))).trans_eq (by
    rw [mul_left_comm,← mul_assoc,coeff_normal,one_mul])

theorem fold_ok [Nonempty J] {M : Mat (I × J)} (h : BlockOK M) : BlockOK (fold M) := by
  obtain ⟨A,e⟩ := factor h.positive
  have b := h.bound
  rw [e,gram_mass] at b
  rw [e,fold_gram]
  refine ⟨posSemidef_conjTranspose_mul_self _,?_⟩
  rw [gram_mass]
  exact (lift_mass A).trans b

theorem fold_pure (u : I × J → ℂ) :
    fold (pureBlock u) = pureBlock (fun x => (↑(coeff J) : ℂ) * ∑ j, u (x,j)) := by
  ext x y
  simp only [fold_entry,pure_apply,map_mul,Complex.conj_ofReal,map_sum,
    ← Finset.mul_sum,← Finset.sum_mul]
  ring

theorem fold_id [DecidableEq J] [Nonempty J] (a : ℝ) :
    fold (a • (1 : Mat (I × J))) = a • (1 : Mat I) := by
  ext x y
  rw [fold_entry]
  by_cases h : x = y
  · subst y
    simp [Matrix.one_apply,Complex.real_smul]
    have d := congrArg Complex.ofReal (coeff_normal J)
    simp only [Complex.ofReal_mul, Complex.ofReal_natCast,Complex.ofReal_pow,
      Complex.ofReal_one] at d
    linear_combination (a : ℂ) * d
  · simp [h]

def reduce (e : I × J ↪ (P → K)) (M : P → Mat K) := fold ((joint M).submatrix e e)

theorem reduce_ok [Nonempty J] (e : I × J ↪ (P → K)) {M : P → Mat K}
    (ok : ∀ p, BlockOK (M p)) : BlockOK (reduce e M) :=
  fold_ok (RingGram.restrict (joint_ok ok) e)

def reduceBra (e : I × J ↪ (P → K)) (v : P → K → ℂ) (i : I) :=
  (↑(coeff J) : ℂ) * ∑ j, ∏ p, v p (e (i,j) p)

omit [DecidableEq P] [Fintype K] in
theorem reduce_pure (e : I × J ↪ (P → K)) (v : P → K → ℂ) :
    reduce e (fun p => pureBlock (v p)) = pureBlock (reduceBra e v) := by
  have eq : (joint (fun p => pureBlock (v p))).submatrix e e =
      pureBlock (fun x => ∏ p, v p (e x p)) := by
    ext x y
    simp only [joint,submatrix_apply,of_apply,pure_apply,map_prod,Finset.prod_mul_distrib]
  rw [reduce,eq,fold_pure]
  rfl

omit [DecidableEq P] [Fintype K] in
theorem reduce_mixed [DecidableEq J] [Nonempty J] [DecidableEq K]
    (e : I × J ↪ (P → K)) (a : ℝ) :
    reduce e (fun _ => a • (1 : Mat K)) =
    (a ^ Fintype.card P) • (1 : Mat I) := by
  have eq : joint (fun _ : P => a • (1 : Mat K)) =
      (a ^ Fintype.card P) • (1 : Mat (P → K)) := by
    ext x y
    by_cases h : x = y
    · subst y; simp [joint,Complex.real_smul]
    · obtain ⟨p,ne⟩ := Function.ne_iff.mp h
      simp only [joint,of_apply,smul_apply,Matrix.one_apply,if_neg h,smul_zero]
      exact Finset.prod_eq_zero (Finset.mem_univ p) (by rw [if_neg ne,smul_zero])
  rw [reduce,eq]
  have sub : ∀ r : ℝ, (r • (1 : Mat (P → K))).submatrix e e =
      r • (1 : Mat (I × J)) := by
    intro r
    ext
    simp [Matrix.one_apply]
  rw [sub,fold_id]

end RingProduct
