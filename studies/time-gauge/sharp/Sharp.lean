import Negativity
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/- Facts behind the test of the gain constraint with the quantum field.
   The first part is about any three systems: two rays and everything
   else. A rule whose every step acts on each of the three separately
   keeps the joint state of the rays, the state of each ray and the
   spectrum of the partial transpose, up to a change of basis on each
   ray. A rule on the two rays alone, with any interaction, keeps the
   spectrum of their joint state. An exchange with the rest keeps
   neither. The second part is real-variable: the map that holds matter
   at fixed fractions of a ray, the number that a change of labels adds
   to the stress, the kernel of the two rays at fixed fractions, and the
   identities behind the energy that a state of one spacetime needs in
   order to look like a solution of the rule. No field, state of a field
   or entropy is defined here. The numbers are in numerics.py. -/
namespace Sharp
open Matrix
open scoped Kronecker

/-! ### Two rays and the rest -/

section rest
variable {p w R : Type*} [Fintype p] [Fintype w] [DecidableEq p] [DecidableEq w]
  [CommRing R] [StarRing R]

/-- The state of the first factor, with the second summed out. -/
def rid (M : Matrix (p × w) (p × w) R) : Matrix p p R :=
  fun i j => ∑ k, M (i, k) (j, k)

/-- The state of the second factor, with the first summed out. -/
def lid (M : Matrix (p × w) (p × w) R) : Matrix w w R :=
  fun k l => ∑ i, M (i, k) (i, l)

omit [Fintype p] [DecidableEq p] [DecidableEq w] [StarRing R] in
/-- For a product it is the first factor times the weight of the second. -/
theorem rid_kronecker (N : Matrix p p R) (N' : Matrix w w R) :
    rid (N ⊗ₖ N') = N'.trace • N := by
  ext i j
  simp only [rid, Matrix.kroneckerMap_apply, Matrix.trace, Matrix.diag_apply, Matrix.smul_apply,
    smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

omit [DecidableEq w] [StarRing R] in
/-- An entry after acting on the rest from the left. -/
theorem rest_left (c : Matrix w w R) (M : Matrix (p × w) (p × w) R) (i : p) (k : w)
    (y : p × w) : (((1 : Matrix p p R) ⊗ₖ c) * M) (i, k) y = ∑ u, c k u * M (i, u) y := by
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

omit [DecidableEq w] [StarRing R] in
/-- An entry after acting on the rest from the right. -/
theorem rest_right (d : Matrix w w R) (M : Matrix (p × w) (p × w) R) (x : p × w) (j : p)
    (k : w) : (M * ((1 : Matrix p p R) ⊗ₖ d)) x (j, k) = ∑ v, M x (j, v) * d v k := by
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    if_true]

omit [DecidableEq p] [StarRing R] in
theorem rid_left (A : Matrix p p R) (M : Matrix (p × w) (p × w) R) :
    rid ((A ⊗ₖ (1 : Matrix w w R)) * M) = A * rid M := by
  ext i j
  simp only [rid, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.mul_sum]
  exact Finset.sum_comm

omit [DecidableEq p] [StarRing R] in
theorem rid_right (B : Matrix p p R) (M : Matrix (p × w) (p × w) R) :
    rid (M * (B ⊗ₖ (1 : Matrix w w R))) = rid M * B := by
  ext i j
  simp only [rid, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_mul]
  exact Finset.sum_comm

omit [StarRing R] in
/-- What is done to the rest alone leaves the first factor's state as it was. -/
theorem rid_rest (c d : Matrix w w R) (M : Matrix (p × w) (p × w) R) (h : d * c = 1) :
    rid (((1 : Matrix p p R) ⊗ₖ c) * M * ((1 : Matrix p p R) ⊗ₖ d)) = rid M := by
  have key : ∀ u v : w, ∑ k, d v k * c k u = if v = u then 1 else 0 := fun u v => by
    have e := congrFun (congrFun h v) u
    simpa only [Matrix.mul_apply, Matrix.one_apply] using e
  ext i j
  simp only [rid, rest_right, rest_left, Finset.sum_mul]
  calc ∑ k, ∑ v, ∑ u, c k u * M (i, u) (j, v) * d v k
      = ∑ v, ∑ u, M (i, u) (j, v) * ∑ k, d v k * c k u := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
    _ = ∑ u, M (i, u) (j, u) := by
        simp only [key, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- **A step that acts on the rest by a unitary changes the first
    factor's state by its own action there and by nothing else.** -/
theorem rid_local (A : Matrix p p R) (c : Matrix w w R) (M : Matrix (p × w) (p × w) R)
    (hc : cᴴ * c = 1) :
    rid ((A ⊗ₖ c) * M * (A ⊗ₖ c)ᴴ) = A * rid M * Aᴴ := by
  have e1 : A ⊗ₖ c = (A ⊗ₖ (1 : Matrix w w R)) * ((1 : Matrix p p R) ⊗ₖ c) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have e2 : (A ⊗ₖ c)ᴴ = ((1 : Matrix p p R) ⊗ₖ cᴴ) * (Aᴴ ⊗ₖ (1 : Matrix w w R)) := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
      Matrix.one_mul]
  rw [e2, e1]
  have e3 : (A ⊗ₖ (1 : Matrix w w R)) * ((1 : Matrix p p R) ⊗ₖ c) * M
        * (((1 : Matrix p p R) ⊗ₖ cᴴ) * (Aᴴ ⊗ₖ (1 : Matrix w w R)))
      = (A ⊗ₖ (1 : Matrix w w R))
        * ((((1 : Matrix p p R) ⊗ₖ c) * M * ((1 : Matrix p p R) ⊗ₖ cᴴ))
          * (Aᴴ ⊗ₖ (1 : Matrix w w R))) := by
    simp only [Matrix.mul_assoc]
  rw [e3, rid_left, rid_right, rid_rest c cᴴ M hc, Matrix.mul_assoc]

omit [DecidableEq w] [StarRing R] in
theorem lid_left (B : Matrix w w R) (M : Matrix (p × w) (p × w) R) :
    lid (((1 : Matrix p p R) ⊗ₖ B) * M) = B * lid M := by
  ext k l
  simp only [lid, rest_left]
  simp only [Matrix.mul_apply, lid, Finset.mul_sum]
  exact Finset.sum_comm

omit [DecidableEq w] [StarRing R] in
theorem lid_right (B : Matrix w w R) (M : Matrix (p × w) (p × w) R) :
    lid (M * ((1 : Matrix p p R) ⊗ₖ B)) = lid M * B := by
  ext k l
  simp only [lid, rest_right]
  simp only [Matrix.mul_apply, lid, Finset.sum_mul]
  exact Finset.sum_comm

omit [StarRing R] in
theorem lid_rest (a d : Matrix p p R) (M : Matrix (p × w) (p × w) R) (h : d * a = 1) :
    lid ((a ⊗ₖ (1 : Matrix w w R)) * M * (d ⊗ₖ (1 : Matrix w w R))) = lid M := by
  have key : ∀ u v : p, ∑ i, d v i * a i u = if v = u then 1 else 0 := fun u v => by
    have e := congrFun (congrFun h v) u
    simpa only [Matrix.mul_apply, Matrix.one_apply] using e
  ext k l
  simp only [lid, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_mul]
  calc ∑ i, ∑ v, ∑ u, a i u * M (u, k) (v, l) * d v i
      = ∑ v, ∑ u, M (u, k) (v, l) * ∑ i, d v i * a i u := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ = ∑ u, M (u, k) (u, l) := by
        simp only [key, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- The same for the second factor. -/
theorem lid_local (a : Matrix p p R) (B : Matrix w w R) (M : Matrix (p × w) (p × w) R)
    (ha : aᴴ * a = 1) :
    lid ((a ⊗ₖ B) * M * (a ⊗ₖ B)ᴴ) = B * lid M * Bᴴ := by
  have e1 : a ⊗ₖ B = ((1 : Matrix p p R) ⊗ₖ B) * (a ⊗ₖ (1 : Matrix w w R)) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have e2 : (a ⊗ₖ B)ᴴ = (aᴴ ⊗ₖ (1 : Matrix w w R)) * ((1 : Matrix p p R) ⊗ₖ Bᴴ) := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
      Matrix.one_mul]
  rw [e2, e1]
  have e3 : ((1 : Matrix p p R) ⊗ₖ B) * (a ⊗ₖ (1 : Matrix w w R)) * M
        * ((aᴴ ⊗ₖ (1 : Matrix w w R)) * ((1 : Matrix p p R) ⊗ₖ Bᴴ))
      = ((1 : Matrix p p R) ⊗ₖ B)
        * (((a ⊗ₖ (1 : Matrix w w R)) * M * (aᴴ ⊗ₖ (1 : Matrix w w R)))
          * ((1 : Matrix p p R) ⊗ₖ Bᴴ)) := by
    simp only [Matrix.mul_assoc]
  rw [e3, lid_left, lid_right, lid_rest a aᴴ M ha, Matrix.mul_assoc]

/-- **A rule on the first factor alone keeps the spectrum of its state.**
    Here the first factor will be the pair of rays, and `A` may make them
    interact in any way. -/
theorem closed (A : Matrix p p R) (c : Matrix w w R) (M : Matrix (p × w) (p × w) R)
    (hA : A * Aᴴ = 1) (hc : cᴴ * c = 1) :
    (rid ((A ⊗ₖ c) * M * (A ⊗ₖ c)ᴴ)).charpoly = (rid M).charpoly := by
  rw [rid_local A c M hc]
  exact Matrix.charpoly_units_conj
    (⟨A, Aᴴ, hA, Matrix.mul_eq_one_comm.mp hA⟩ : (Matrix p p R)ˣ) (rid M)

end rest

section three
variable {m n w R : Type*} [Fintype m] [Fintype n] [Fintype w]
  [DecidableEq m] [DecidableEq n] [DecidableEq w] [CommRing R] [StarRing R]

/-- **A rule without interaction keeps everything about the two rays.**
    Let `a`, `b` and `c` be unitaries on the first ray, the second ray and
    the rest, and let the state be anything at all. After the step the
    joint state of the rays, its partial transpose and the state of each
    ray have the spectra they had before. The mutual information and the
    negativity are functions of these spectra. -/
theorem flat (a : Matrix m m R) (b : Matrix n n R) (c : Matrix w w R)
    (M : Matrix ((m × n) × w) ((m × n) × w) R)
    (ha : a * aᴴ = 1) (hb : b * bᴴ = 1) (hc : cᴴ * c = 1) :
    (rid (((a ⊗ₖ b) ⊗ₖ c) * M * ((a ⊗ₖ b) ⊗ₖ c)ᴴ)).charpoly = (rid M).charpoly
    ∧ (Negativity.ptr (rid (((a ⊗ₖ b) ⊗ₖ c) * M * ((a ⊗ₖ b) ⊗ₖ c)ᴴ))).charpoly
        = (Negativity.ptr (rid M)).charpoly
    ∧ (rid (rid (((a ⊗ₖ b) ⊗ₖ c) * M * ((a ⊗ₖ b) ⊗ₖ c)ᴴ))).charpoly
        = (rid (rid M)).charpoly
    ∧ (lid (rid (((a ⊗ₖ b) ⊗ₖ c) * M * ((a ⊗ₖ b) ⊗ₖ c)ᴴ))).charpoly
        = (lid (rid M)).charpoly := by
  have ha' : aᴴ * a = 1 := Matrix.mul_eq_one_comm.mp ha
  have hb' : bᴴ * b = 1 := Matrix.mul_eq_one_comm.mp hb
  have hab : (a ⊗ₖ b) * (a ⊗ₖ b)ᴴ = 1 := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ha, hb,
      Matrix.one_kronecker_one]
  rw [rid_local (a ⊗ₖ b) c M hc]
  refine ⟨?_, Negativity.ptr_spectrum a b (rid M) ha hb, ?_, ?_⟩
  · exact Matrix.charpoly_units_conj
      (⟨a ⊗ₖ b, (a ⊗ₖ b)ᴴ, hab, Matrix.mul_eq_one_comm.mp hab⟩ :
        (Matrix (m × n) (m × n) R)ˣ) (rid M)
  · rw [rid_local a b (rid M) hb']
    exact Matrix.charpoly_units_conj (⟨a, aᴴ, ha, ha'⟩ : (Matrix m m R)ˣ) (rid (rid M))
  · rw [lid_local a b (rid M) ha']
    exact Matrix.charpoly_units_conj (⟨b, bᴴ, hb, hb'⟩ : (Matrix n n R)ˣ) (lid (rid M))

omit [Fintype m] [Fintype n] [Fintype w] [DecidableEq m] [DecidableEq n] [DecidableEq w]
  [StarRing R] in
/-- Steps without interaction compose to a step without interaction, so
    the statement holds for any number of them and for laws that differ
    from step to step. -/
theorem steps [Fintype m] [Fintype n] [Fintype w]
    (a a' : Matrix m m R) (b b' : Matrix n n R) (c c' : Matrix w w R) :
    ((a ⊗ₖ b) ⊗ₖ c) * ((a' ⊗ₖ b') ⊗ₖ c') = ((a * a') ⊗ₖ (b * b')) ⊗ₖ (c * c') := by
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]

end three

section swap
variable {p R : Type*} [Fintype p] [CommRing R]

/-- **An exchange with the rest brings the rest's state in.** The pair of
    rays is exchanged with a copy of itself held in the rest. For rays
    `m × n` this is an exchange of the first ray with its copy and of the
    second with its copy, and it contains no term between the rays. -/
theorem exchange (N N' : Matrix p p R) :
    rid ((N ⊗ₖ N').submatrix Prod.swap Prod.swap) = N.trace • N' := by
  ext i j
  simp only [rid, Matrix.submatrix_apply, Prod.swap_prod_mk, Matrix.kroneckerMap_apply,
    Matrix.trace, Matrix.diag_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]

end swap

/-! ### A change that no rule on the rays can make -/

section pair

/-- Two two-level rays with nothing known about them. -/
def blank : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℚ := (1 / 4 : ℚ) • 1

/-- The same rays fully entangled, in the state of |00⟩ + |11⟩. -/
def linked : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℚ :=
  (1 / 2 : ℚ) • Negativity.pairState 1 1

/-- Each ray alone is in the same state in both. -/
theorem same_rays : rid blank = rid linked ∧ lid blank = lid linked := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [rid, lid, blank, linked, Negativity.pairState, Negativity.pairVec] <;> norm_num

/-- **Their joint states have different spectra.** By `closed` no rule on
    the two rays alone carries one to the other, whatever interaction it
    contains. By `exchange` an exchange with the rest does. -/
theorem other_joint : blank.charpoly ≠ linked.charpoly := by
  intro h
  have d1 : blank.det = (1 / 4 : ℚ) ^ 4 := by
    simp [blank]
  have d2 : linked.det = 0 := by
    refine Matrix.det_eq_zero_of_row_eq_zero ((0 : Fin 2), (1 : Fin 2)) fun j => ?_
    simp [linked, Negativity.pairState, Negativity.pairVec]
  have e : blank.det = linked.det := by
    rw [Matrix.det_eq_sign_charpoly_coeff, Matrix.det_eq_sign_charpoly_coeff, h]
  rw [d1, d2] at e
  norm_num at e

end pair

end Sharp

namespace Sharp
open Real

/-! ### Labels, and the number a change of labels adds to the stress -/

/-- The Schwarzian from the first three derivatives. -/
noncomputable def sch (f1 f2 f3 : ℝ) : ℝ := f3 / f1 - 3 / 2 * (f2 / f1) ^ 2

/-- The source paper's label `v` sits at the affine fraction
    `sinh (a v) / sinh a`, with `a` half the width over the radius. These
    are its first three derivatives. -/
theorem label_deriv (a v : ℝ) :
    HasDerivAt (fun v => sinh (a * v) / sinh a) (a * cosh (a * v) / sinh a) v
    ∧ HasDerivAt (fun v => a * cosh (a * v) / sinh a) (a ^ 2 * sinh (a * v) / sinh a) v
    ∧ HasDerivAt (fun v => a ^ 2 * sinh (a * v) / sinh a) (a ^ 3 * cosh (a * v) / sinh a) v := by
  have h : HasDerivAt (fun v : ℝ => a * v) a v := by
    simpa using (hasDerivAt_id v).const_mul a
  have hs : HasDerivAt (fun v : ℝ => sinh (a * v)) (cosh (a * v) * a) v :=
    (Real.hasDerivAt_sinh (a * v)).comp v h
  have hc : HasDerivAt (fun v : ℝ => cosh (a * v)) (sinh (a * v) * a) v :=
    (Real.hasDerivAt_cosh (a * v)).comp v h
  refine ⟨?_, ?_, ?_⟩
  · convert hs.div_const (sinh a) using 1
    ring
  · convert (hc.const_mul a).div_const (sinh a) using 1
    ring
  · convert (hs.const_mul (a ^ 2)).div_const (sinh a) using 1
    ring

/-- **The change from the paper's labels to affine fractions adds a number
    to the stress, and the number is not zero.** It depends on the reading
    through `a` and on nothing in the matter, so it changes a solution by a
    phase. The changes between the three rules of the JT note are linear
    fractional and add nothing (`sch_lf` in apart/Apart.lean). -/
theorem label_number (a v : ℝ) (ha : sinh a ≠ 0) (h0 : a ≠ 0) :
    sch (a * cosh (a * v) / sinh a) (a ^ 2 * sinh (a * v) / sinh a)
        (a ^ 3 * cosh (a * v) / sinh a)
      = a ^ 2 - 3 / 2 * a ^ 2 * (sinh (a * v) / cosh (a * v)) ^ 2 := by
  have hc : cosh (a * v) ≠ 0 := (Real.cosh_pos _).ne'
  unfold sch
  field_simp

/-! ### Matter held at fixed fractions, seen in one spacetime -/

/-- The map of the circle that keeps the affine fraction of each point of
    the right ray while its half angle goes from `σ₀` to `σ`. Here
    `k = tan σ / tan σ₀`. -/
noncomputable def keep (k σ₀ σ θ : ℝ) : ℝ := 2 * arctan (k * tan ((θ + σ₀) / 2)) - σ

/-- The affine distance from the tip is multiplied by `k`. -/
theorem keep_fraction (k σ₀ σ θ : ℝ) :
    tan ((keep k σ₀ σ θ + σ) / 2) = k * tan ((θ + σ₀) / 2) := by
  have e : (keep k σ₀ σ θ + σ) / 2 = arctan (k * tan ((θ + σ₀) / 2)) := by
    unfold keep
    ring
  rw [e, Real.tan_arctan]

/-- Its slope. -/
theorem keep_deriv (k σ₀ σ θ : ℝ) (h : cos ((θ + σ₀) / 2) ≠ 0) :
    HasDerivAt (keep k σ₀ σ)
      (k * (1 + tan ((θ + σ₀) / 2) ^ 2) / (1 + (k * tan ((θ + σ₀) / 2)) ^ 2)) θ := by
  have hin : HasDerivAt (fun θ : ℝ => (θ + σ₀) / 2) (1 / 2) θ :=
    ((hasDerivAt_id θ).add_const σ₀).div_const 2
  have hout : HasDerivAt tan (1 / cos ((θ + σ₀) / 2) ^ 2) ((θ + σ₀) / 2) :=
    Real.hasDerivAt_tan h
  have ht0 := HasDerivAt.comp (h₂ := tan) (h := fun θ : ℝ => (θ + σ₀) / 2) θ hout hin
  have ht : HasDerivAt (fun θ : ℝ => tan ((θ + σ₀) / 2))
      (1 / cos ((θ + σ₀) / 2) ^ 2 * (1 / 2)) θ := ht0
  have ha := ((ht.const_mul k).arctan.const_mul 2).sub_const σ
  have hsq : 1 / cos ((θ + σ₀) / 2) ^ 2 = 1 + tan ((θ + σ₀) / 2) ^ 2 := by
    rw [tan_eq_sin_div_cos]
    have := sin_sq_add_cos_sq ((θ + σ₀) / 2)
    field_simp
    linarith
  have hp : (1 : ℝ) + (k * tan ((θ + σ₀) / 2)) ^ 2 ≠ 0 := by positivity
  convert ha using 1
  rw [hsq]
  field_simp

/-- At the tip the slope is `k`. -/
theorem tip_slope (k σ₀ : ℝ) :
    k * (1 + tan ((-σ₀ + σ₀) / 2) ^ 2) / (1 + (k * tan ((-σ₀ + σ₀) / 2)) ^ 2) = k := by
  simp

/-- At the corner it is `sin 2σ / sin 2σ₀`. -/
theorem corner_slope (σ₀ σ : ℝ) (h0 : cos σ₀ ≠ 0) (h1 : sin σ₀ ≠ 0) (h2 : cos σ ≠ 0) :
    tan σ / tan σ₀ * (1 + tan ((σ₀ + σ₀) / 2) ^ 2)
        / (1 + (tan σ / tan σ₀ * tan ((σ₀ + σ₀) / 2)) ^ 2)
      = sin (2 * σ) / sin (2 * σ₀) := by
  have e : (σ₀ + σ₀) / 2 = σ₀ := by ring
  have ht0 : tan σ₀ ≠ 0 := by
    rw [tan_eq_sin_div_cos]
    exact div_ne_zero h1 h0
  have e2 : tan σ / tan σ₀ * tan σ₀ = tan σ := div_mul_cancel₀ _ ht0
  rw [e, e2, sin_two_mul, sin_two_mul, tan_eq_sin_div_cos, tan_eq_sin_div_cos]
  have s0 := sin_sq_add_cos_sq σ₀
  have s1 := sin_sq_add_cos_sq σ
  have q0 : 1 + (sin σ₀ / cos σ₀) ^ 2 = 1 / cos σ₀ ^ 2 := by
    field_simp
    linarith
  have q1 : 1 + (sin σ / cos σ) ^ 2 = 1 / cos σ ^ 2 := by
    field_simp
    linarith
  rw [q0, q1]
  field_simp

/-- The product of the two slopes. -/
theorem slopes_product (σ₀ σ : ℝ) (h0 : cos σ₀ ≠ 0) (h1 : sin σ₀ ≠ 0) (h2 : cos σ ≠ 0) :
    sin (2 * σ) / sin (2 * σ₀) * (tan σ / tan σ₀) = sin σ ^ 2 / sin σ₀ ^ 2 := by
  rw [sin_two_mul, sin_two_mul, tan_eq_sin_div_cos, tan_eq_sin_div_cos]
  field_simp

/-- **The two rays at fixed fractions.** The correlation of the currents
    at affine distances `u` and `u'`, written in the fractions `q` and
    `q'` of a ray of length `b L`, depends on the reading through `b`
    alone. -/
theorem fraction_kernel (L b q q' : ℝ) (hL : L ≠ 0) (h : 1 + b ^ 2 * q * q' ≠ 0) :
    L ^ 2 * (b * L) * (b * L) / (L ^ 2 + q * (b * L) * (q' * (b * L))) ^ 2
      = b ^ 2 / (1 + b ^ 2 * q * q') ^ 2 := by
  have e : L ^ 2 + q * (b * L) * (q' * (b * L)) = L ^ 2 * (1 + b ^ 2 * q * q') := by ring
  rw [e]
  field_simp

/-- **So the lowest state of one spacetime is a different state of the two
    rays, at fixed fractions, at every reading.** It is not a solution of
    the rule at two readings. -/
theorem vacuum_moves (b b₀ : ℝ) (hb : 0 < b) (hb₀ : 0 < b₀)
    (h : ∀ q q' : ℝ, b ^ 2 / (1 + b ^ 2 * q * q') ^ 2 = b₀ ^ 2 / (1 + b₀ ^ 2 * q * q') ^ 2) :
    b = b₀ := by
  have e := h 0 0
  simp only [mul_zero, add_zero, one_pow, div_one] at e
  have f : (b - b₀) * (b + b₀) = 0 := by linear_combination e
  rcases mul_eq_zero.mp f with g | g
  · linarith
  · linarith

/-- **A solution of the rule is the same picture enlarged.** The solution
    that agrees with the lowest state at the reading `log b₀` is, at the
    reading `log b`, the lowest state of a strip whose radius has grown
    with the diamond, from `L` to `L b / b₀`. -/
theorem magnified (L b b₀ q q' : ℝ) (hL : L ≠ 0) (hb : b ≠ 0) (hb₀ : b₀ ≠ 0)
    (h : 1 + b₀ ^ 2 * q * q' ≠ 0) :
    (L * b / b₀) ^ 2 * (b * L) * (b * L)
        / ((L * b / b₀) ^ 2 + q * (b * L) * (q' * (b * L))) ^ 2
      = b₀ ^ 2 / (1 + b₀ ^ 2 * q * q') ^ 2 := by
  have e : (L * b / b₀) ^ 2 + q * (b * L) * (q' * (b * L))
      = (L * b / b₀) ^ 2 * (1 + b₀ ^ 2 * q * q') := by
    field_simp
  rw [e]
  field_simp

/-- **No symmetry of the lowest state carries the rays at one reading to
    the rays at another.** With `a = tan (σ / 2)` the ends of the rays are
    at `±a` and `±1/a`. A linear fractional map `(α z + β) / (γ z + δ)`
    that sends the four ends at one reading to the four at another exists
    only when the readings agree. `x` and `y` stand for `1/a₀` and `1/a`. -/
theorem no_common_symmetry (α β γ δ a a₀ x y : ℝ) (ha : 0 < a) (ha1 : a < 1)
    (h0 : 0 < a₀) (h01 : a₀ < 1) (hx : x * a₀ = 1) (hy : y * a = 1)
    (det : α * δ - β * γ ≠ 0)
    (e1 : α * (-a₀) + β = (-a) * (γ * (-a₀) + δ))
    (e2 : α * a₀ + β = a * (γ * a₀ + δ))
    (e3 : α * x + β = y * (γ * x + δ))
    (e4 : α * (-x) + β = (-y) * (γ * (-x) + δ)) : a = a₀ := by
  have hβ : β = a * a₀ * γ := by linear_combination (e1 + e2) / 2
  have hα : α * a₀ = a * δ := by linear_combination (e2 - e1) / 2
  have hβ' : β = x * y * γ := by linear_combination (e3 + e4) / 2
  have hα' : α * x = y * δ := by linear_combination (e3 - e4) / 2
  have hγ : γ * ((a * a₀) ^ 2 - 1) = 0 := by
    linear_combination (a * a₀) * (hβ' - hβ) + γ * (y * a) * hx + γ * hy
  have hlt : (a * a₀) ^ 2 - 1 ≠ 0 := by
    have p : 0 < a * a₀ := mul_pos ha h0
    have q : a * a₀ < 1 := by nlinarith
    nlinarith
  have γ0 : γ = 0 := (mul_eq_zero.mp hγ).resolve_right hlt
  have β0 : β = 0 := by rw [hβ, γ0, mul_zero]
  have hα2 : α * a = δ * a₀ := by
    linear_combination (a * a₀) * hα' - α * a * hx + δ * a₀ * hy
  have hprod : α * δ * (a₀ ^ 2 - a ^ 2) = 0 := by
    linear_combination δ * a₀ * hα - a * δ * hα2
  have hαδ : α * δ ≠ 0 := by
    rw [β0, zero_mul, sub_zero] at det
    exact det
  have hsq : a₀ ^ 2 - a ^ 2 = 0 := (mul_eq_zero.mp hprod).resolve_left hαδ
  nlinarith

/-! ### The energy of looking like a solution -/

/-- For a map of constant Schwarzian `2 ν²` the two-point combination is
    `ν² / sin² (ν (x - y))`. It is written here for `tan (ν x)`, and it is
    unchanged by a linear fractional map applied afterwards (`kernel_lf`
    in field/Field.lean). -/
theorem const_kernel (ν x y : ℝ) (hx : cos (ν * x) ≠ 0) (hy : cos (ν * y) ≠ 0)
    (hs : sin (ν * (x - y)) ≠ 0) :
    ν * (1 + tan (ν * x) ^ 2) * (ν * (1 + tan (ν * y) ^ 2)) / (tan (ν * x) - tan (ν * y)) ^ 2
      = ν ^ 2 / sin (ν * (x - y)) ^ 2 := by
  have e : ν * (x - y) = ν * x - ν * y := by ring
  rw [e, sin_sub] at hs ⊢
  have sx := sin_sq_add_cos_sq (ν * x)
  have sy := sin_sq_add_cos_sq (ν * y)
  rw [tan_eq_sin_div_cos, tan_eq_sin_div_cos]
  have qx : 1 + (sin (ν * x) / cos (ν * x)) ^ 2 = 1 / cos (ν * x) ^ 2 := by
    field_simp
    linarith
  have qy : 1 + (sin (ν * y) / cos (ν * y)) ^ 2 = 1 / cos (ν * y) ^ 2 := by
    field_simp
    linarith
  have d : sin (ν * x) / cos (ν * x) - sin (ν * y) / cos (ν * y)
      = (sin (ν * x) * cos (ν * y) - cos (ν * x) * sin (ν * y))
        / (cos (ν * x) * cos (ν * y)) := by
    field_simp
  rw [qx, qy, d]
  field_simp

/-- The second derivative over the first, less twice the first over the
    difference of two values, is `-2 ν cot (ν (x - y))`. -/
theorem const_connection (ν x y : ℝ) (hx : cos (ν * x) ≠ 0) (hy : cos (ν * y) ≠ 0)
    (hs : sin (ν * (x - y)) ≠ 0) :
    2 * ν * tan (ν * x) - 2 * (ν * (1 + tan (ν * x) ^ 2)) / (tan (ν * x) - tan (ν * y))
      = -(2 * ν * cos (ν * (x - y)) / sin (ν * (x - y))) := by
  have e : ν * (x - y) = ν * x - ν * y := by ring
  rw [e, sin_sub] at hs
  rw [e, sin_sub, cos_sub]
  have sx := sin_sq_add_cos_sq (ν * x)
  rw [tan_eq_sin_div_cos, tan_eq_sin_div_cos]
  have qx : 1 + (sin (ν * x) / cos (ν * x)) ^ 2 = 1 / cos (ν * x) ^ 2 := by
    field_simp
    linarith
  have d : sin (ν * x) / cos (ν * x) - sin (ν * y) / cos (ν * y)
      = (sin (ν * x) * cos (ν * y) - cos (ν * x) * sin (ν * y))
        / (cos (ν * x) * cos (ν * y)) := by
    field_simp
  rw [qx, d]
  field_simp
  linear_combination (ν * cos (ν * y)) * sx

/-- That combination is unchanged by a linear fractional map applied
    afterwards. The arguments on the left are the value and the first two
    derivatives of the composite. -/
theorem connection_lf (α β γ δ g h g1 g2 : ℝ) (det : α * δ - β * γ ≠ 0)
    (hg : γ * g + δ ≠ 0) (hh : γ * h + δ ≠ 0) (h1 : g1 ≠ 0) (hgh : g ≠ h) :
    ((α * δ - β * γ) * g2 / (γ * g + δ) ^ 2
          - 2 * γ * (α * δ - β * γ) * g1 ^ 2 / (γ * g + δ) ^ 3)
        / ((α * δ - β * γ) * g1 / (γ * g + δ) ^ 2)
      - 2 * ((α * δ - β * γ) * g1 / (γ * g + δ) ^ 2)
        / ((α * g + β) / (γ * g + δ) - (α * h + β) / (γ * h + δ))
      = g2 / g1 - 2 * g1 / (g - h) := by
  have hd : g - h ≠ 0 := sub_ne_zero.mpr hgh
  have key : (α * g + β) / (γ * g + δ) - (α * h + β) / (γ * h + δ)
      = (α * δ - β * γ) * (g - h) / ((γ * g + δ) * (γ * h + δ)) := by
    rw [div_sub_div _ _ hg hh]
    congr 1
    ring
  rw [key]
  field_simp
  ring

/-- The condition that fixes `ν` in a wedge, in the half-angle variable
    `a₀ = tan (σ₀ / 2)`. The wedge runs from the corner of one ray, where
    the value is `a₀` and the slope `1/c`, to the tip of the other, where
    the value is `1/a₀` and the slope `1/t`. -/
theorem matching (a₀ c t : ℝ) (h0 : a₀ ≠ 0) (h1 : 1 - a₀ ^ 2 ≠ 0) (hc : c ≠ 0) (ht : t ≠ 0) :
    (1 + a₀ ^ 2) / (2 * c) * ((1 + (1 / a₀) ^ 2) / (2 * t)) / (a₀ - 1 / a₀) ^ 2
      = (1 + a₀ ^ 2) ^ 2 / (4 * (c * t) * (1 - a₀ ^ 2) ^ 2) := by
  have e : a₀ - 1 / a₀ = -(1 - a₀ ^ 2) / a₀ := by
    field_simp
    ring
  rw [e]
  field_simp
  ring

/-- The part of the jump at a corner that comes from the two neighbours. -/
theorem corner_piece (a₀ c : ℝ) (h0 : a₀ ≠ 0) (h1 : 1 - a₀ ^ 2 ≠ 0) (hc : c ≠ 0) :
    2 * ((1 + a₀ ^ 2) / (2 * c)) * (1 / (a₀ - 1 / a₀) - 1 / (a₀ - -a₀))
      = -((1 + a₀ ^ 2) ^ 2 / (2 * c * a₀ * (1 - a₀ ^ 2))) := by
  have e : a₀ - 1 / a₀ = -(1 - a₀ ^ 2) / a₀ := by
    field_simp
    ring
  have e' : a₀ - -a₀ = 2 * a₀ := by ring
  rw [e, e']
  field_simp
  ring

/-- The same at a tip. -/
theorem tip_piece (a₀ t : ℝ) (h0 : a₀ ≠ 0) (h1 : 1 - a₀ ^ 2 ≠ 0) (ht : t ≠ 0) :
    2 * ((1 + (1 / a₀) ^ 2) / (2 * t)) * (1 / (1 / a₀ - -(1 / a₀)) - 1 / (1 / a₀ - a₀))
      = -((1 + a₀ ^ 2) ^ 2 / (2 * t * a₀ * (1 - a₀ ^ 2))) := by
  have e : 1 / a₀ - a₀ = (1 - a₀ ^ 2) / a₀ := by
    field_simp
  have e' : 1 / a₀ - -(1 / a₀) = 2 / a₀ := by ring
  rw [e, e']
  field_simp
  ring

/-- With the corner slope `sin 2σ / sin 2σ₀` the jump at a corner is
    `2 ν cot (ν ℓ) - tan σ`. This is the part without `ν`. -/
theorem corner_trig (σ : ℝ) (hc : cos σ ≠ 0) (hs : sin σ ≠ 0) :
    cos σ / sin σ - 2 / sin (2 * σ) = -(sin σ / cos σ) := by
  have s := sin_sq_add_cos_sq σ
  rw [sin_two_mul]
  field_simp
  linear_combination s

/-- With the tip slope `tan σ / tan σ₀` the jump at a tip is
    `2 ν cot (ν ℓ) - cot σ tan² σ₀`. This is the part without `ν`. -/
theorem tip_trig (σ₀ σ : ℝ) (h0 : cos σ₀ ≠ 0) (h1 : sin σ₀ ≠ 0) (hc : cos σ ≠ 0)
    (hs : sin σ ≠ 0) :
    cos σ / sin σ - 2 / (tan σ / tan σ₀ * sin (2 * σ₀))
      = -(cos σ / sin σ * tan σ₀ ^ 2) := by
  have s := sin_sq_add_cos_sq σ₀
  rw [sin_two_mul, tan_eq_sin_div_cos, tan_eq_sin_div_cos]
  field_simp
  linear_combination s

/-- **The least energy, among relabelled lowest states, of a state of one
    spacetime whose rays of half angle `σ` are exactly as the lowest state
    has them at `σ₀`.** `ℓ = π - 2σ` is the width of a wedge and `ν` solves
    `sin (ν ℓ) / ν = 2 sin σ cot σ₀`. -/
noncomputable def cost (ν ℓ σ₀ σ : ℝ) : ℝ :=
  (ℓ * (1 - 4 * ν ^ 2) - 8 * ν * (cos (ν * ℓ) / sin (ν * ℓ)) + 2 * tan σ
    + 2 * (1 / tan σ * tan σ₀ ^ 2)) / 12

/-- It is the energy inside two wedges and four jumps. -/
theorem cost_parts (ν ℓ σ₀ σ : ℝ) :
    2 * (ℓ * ((1 - 4 * ν ^ 2) / 24)
        - ((2 * ν * (cos (ν * ℓ) / sin (ν * ℓ)) - tan σ)
          + (2 * ν * (cos (ν * ℓ) / sin (ν * ℓ)) - 1 / tan σ * tan σ₀ ^ 2)) / 12)
      = cost ν ℓ σ₀ σ := by
  unfold cost
  ring

/-- With no change of reading `ν` is one half, and the condition holds. -/
theorem matching_zero (σ : ℝ) (hs : sin σ ≠ 0) :
    sin (1 / 2 * (π - 2 * σ)) / (1 / 2) = 2 * sin σ * (cos σ / sin σ) := by
  have e : 1 / 2 * (π - 2 * σ) = π / 2 - σ := by ring
  rw [e, sin_pi_div_two_sub]
  field_simp

/-- And the energy is zero. -/
theorem cost_zero (σ : ℝ) (hc : cos σ ≠ 0) :
    cost (1 / 2) (π - 2 * σ) σ σ = 0 := by
  have e : 1 / 2 * (π - 2 * σ) = π / 2 - σ := by ring
  unfold cost
  rw [e, sin_pi_div_two_sub, cos_pi_div_two_sub, tan_eq_sin_div_cos]
  field_simp
  ring

/-- **A second way to look like a solution.** For the relabelling
    `tan F = lam tan θ` of apart/Apart.lean, whose energy is
    `(F'² - 1) / 8`, this is a primitive of `F'²`. Over a full turn the
    first term grows by `π (lam² + 1) / lam` and the second returns. -/
theorem dilation_primitive (lam θ : ℝ) (hθ : cos θ ≠ 0) :
    HasDerivAt (fun θ => (lam ^ 2 + 1) / 2 * arctan (lam * tan θ)
        + lam * (lam ^ 2 - 1) / 2 * (tan θ / (1 + lam ^ 2 * tan θ ^ 2)))
      (lam * (lam * (1 + tan θ ^ 2) / (1 + lam ^ 2 * tan θ ^ 2)) ^ 2) θ := by
  have ht : HasDerivAt tan (1 / cos θ ^ 2) θ := Real.hasDerivAt_tan hθ
  have h1 := (ht.const_mul lam).arctan
  have h2 : HasDerivAt (fun x => 1 + lam ^ 2 * tan x ^ 2)
      (lam ^ 2 * (2 * tan θ * (1 / cos θ ^ 2))) θ := by
    have := ((ht.pow 2).const_mul (lam ^ 2)).const_add 1
    convert this using 1
    simp
  have hp : (1 : ℝ) + lam ^ 2 * tan θ ^ 2 ≠ 0 := by positivity
  have hp' : (1 : ℝ) + (lam * tan θ) ^ 2 ≠ 0 := by positivity
  have h3 := ht.div h2 hp
  have hsq : 1 / cos θ ^ 2 = 1 + tan θ ^ 2 := by
    rw [tan_eq_sin_div_cos]
    have := sin_sq_add_cos_sq θ
    field_simp
    linarith
  convert (h1.const_mul ((lam ^ 2 + 1) / 2)).add (h3.const_mul (lam * (lam ^ 2 - 1) / 2)) using 1
  rw [hsq]
  field_simp
  ring

/-- **Its energy.** With `lam = e^{-d}` for a change `d` of the reading,
    `(π / 8)(lam + 1/lam - 2)` is `(π / 2) sinh² (d / 2)`. -/
theorem dilation_cost (d : ℝ) :
    π / 8 * (exp (-d) + 1 / exp (-d) - 2) = π / 2 * sinh (d / 2) ^ 2 := by
  have h1 : exp (-(d / 2)) = (exp (d / 2))⁻¹ := Real.exp_neg _
  have h2 : exp (-d) = (exp (d / 2))⁻¹ * (exp (d / 2))⁻¹ := by
    rw [← h1, ← Real.exp_add]
    congr 1
    ring
  have hE : exp (d / 2) ≠ 0 := (Real.exp_pos _).ne'
  rw [Real.sinh_eq, h1, h2]
  field_simp
  ring

/-- It is positive unless the reading is unchanged. -/
theorem dilation_cost_pos (d : ℝ) (hd : d ≠ 0) : 0 < π / 2 * sinh (d / 2) ^ 2 := by
  have h : sinh (d / 2) ≠ 0 := by
    rw [Ne, Real.sinh_eq_zero]
    intro h
    exact hd (by linarith)
  positivity

end Sharp

#print axioms Sharp.rid_kronecker
#print axioms Sharp.rest_left
#print axioms Sharp.rest_right
#print axioms Sharp.rid_left
#print axioms Sharp.rid_right
#print axioms Sharp.rid_rest
#print axioms Sharp.rid_local
#print axioms Sharp.lid_left
#print axioms Sharp.lid_right
#print axioms Sharp.lid_rest
#print axioms Sharp.lid_local
#print axioms Sharp.closed
#print axioms Sharp.flat
#print axioms Sharp.steps
#print axioms Sharp.exchange
#print axioms Sharp.same_rays
#print axioms Sharp.other_joint
#print axioms Sharp.label_deriv
#print axioms Sharp.label_number
#print axioms Sharp.keep_fraction
#print axioms Sharp.keep_deriv
#print axioms Sharp.tip_slope
#print axioms Sharp.corner_slope
#print axioms Sharp.slopes_product
#print axioms Sharp.fraction_kernel
#print axioms Sharp.vacuum_moves
#print axioms Sharp.magnified
#print axioms Sharp.no_common_symmetry
#print axioms Sharp.const_kernel
#print axioms Sharp.const_connection
#print axioms Sharp.connection_lf
#print axioms Sharp.matching
#print axioms Sharp.corner_piece
#print axioms Sharp.tip_piece
#print axioms Sharp.corner_trig
#print axioms Sharp.tip_trig
#print axioms Sharp.cost_parts
#print axioms Sharp.matching_zero
#print axioms Sharp.cost_zero
#print axioms Sharp.dilation_primitive
#print axioms Sharp.dilation_cost
#print axioms Sharp.dilation_cost_pos
