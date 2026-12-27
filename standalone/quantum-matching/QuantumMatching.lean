import ClockMatching
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
Clock Choice, pp. 4–5. Finite quantum matching for arbitrary decompositions,
including singular density matrices and zero-probability outcomes.
-/
noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder RealInnerProductSpace
namespace QuantumMatching
open ClockMatching
variable {N I J K : Type*} [Fintype N] [Fintype I] [Fintype J] [Fintype K]
abbrev Mat (N : Type*) := Matrix N N ℂ
abbrev HS (N : Type*) := EuclideanSpace ℂ (N × N)
def vec (A : Mat N) : HS N := WithLp.toLp 2 fun p => A p.2 p.1

theorem inner_trace (A B : Mat N) : ⟪vec A, vec B⟫ = (Aᴴ * B).trace.re := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  simp only [vec, PiLp.toLp_apply, trace, diag_apply, mul_apply, conjTranspose_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm]
  rfl

theorem vec_sum (F : I → Mat N) : ∑ i, vec (F i) = vec (∑ i, F i) := by
  ext p
  let proj : HS N →ₗ[ℂ] ℂ := PiLp.projₗ 2 (fun _ : N × N => ℂ) p
  change proj (∑ i, vec (F i)) = (∑ i, F i) p.2 p.1
  rw [map_sum, Matrix.sum_apply]
  rfl

theorem inner_pos {A B : Mat N} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ ⟪vec A, vec B⟫ := by
  classical
  rw [inner_trace, hA.isHermitian.eq]
  obtain ⟨C, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB.nonneg
  rw [Matrix.star_eq_conjTranspose]
  rw [← Matrix.mul_assoc, trace_mul_cycle A]
  exact (Complex.nonneg_iff.mp (hA.mul_mul_conjTranspose_same C).trace_nonneg).1

variable [DecidableEq N]
def pinv (T : Mat N) := cfc (fun x : ℝ => x⁻¹) T

theorem pinv_hermitian (T : Mat N) : (pinv T).IsHermitian :=
  (show IsSelfAdjoint (cfc (fun x : ℝ => x⁻¹) T) from .cfc)

theorem pinv_id {T : Mat N} (hT : T.IsHermitian) : T * pinv T * T = T := by
  have cont (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ T) := by
    rw [continuousOn_iff_continuous_restrict]
    fun_prop
  have one := cfc_id ℝ T (show IsSelfAdjoint T from hT)
  calc
    _ = (cfc (id : ℝ → ℝ) T * cfc (fun x : ℝ => x⁻¹) T) * cfc (id : ℝ → ℝ) T := by
      rw [one]; rfl
    _ = T := by
      rw [← cfc_mul _ _ _ (cont _) (cont _), ← cfc_mul _ _ _ (cont _) (cont _)]
      exact (cfc_congr (by intro x _; exact mul_inv_mul_cancel x)).trans one

/-- A reconstruction with the generalized inverse of a fourth root.
No full-rank or strictly positive weight hypothesis is needed. -/
theorem support {T : Mat N} (hT : T.IsHermitian)
    (F : I → Mat N) (pos : ∀ i, (F i).PosSemidef)
    (total : ∑ i, F i = T * T * (T * T)) (i : I) :
    T * (pinv T * F i * pinv T) * T = F i := by
  let Q := 1 - pinv T * T
  have tq : T * Q = 0 := by
    simp only [Q, mul_sub, mul_one, ← mul_assoc, pinv_id hT, sub_self]
  have none : ∑ j, Qᴴ * F j * Q = 0 := by
    rw [← Matrix.sum_mul, ← Matrix.mul_sum, total]
    simp only [mul_assoc, tq, mul_zero]
  have each := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => ((pos j).conjTranspose_mul_mul_same Q).nonneg)).mp none i (Finset.mem_univ i)
  have kills : F i * Q = 0 := by
    obtain ⟨B, eq⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (pos i).nonneg
    rw [Matrix.star_eq_conjTranspose] at eq
    have kill : B * Q = 0 := by
      apply Matrix.conjTranspose_mul_self_eq_zero.mp
      rw [eq] at each
      rw [conjTranspose_mul]
      simpa only [mul_assoc] using each
    rw [eq, mul_assoc, kill, mul_zero]
  have right : F i * (pinv T * T) = F i := by
    simp only [Q, mul_sub, mul_one, sub_eq_zero] at kills
    exact kills.symm
  have left := congrArg Matrix.conjTranspose right
  rw [conjTranspose_mul, conjTranspose_mul, hT.eq, (pinv_hermitian T).eq,
      (pos i).isHermitian.eq] at left
  simp only [mul_assoc] at left ⊢
  rw [right, left]

theorem pinv_commute {T : Mat N} (hT : T.IsHermitian) : pinv T * T = T * pinv T := by
  have cont (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ T) := by
    rw [continuousOn_iff_continuous_restrict]
    fun_prop
  have one := cfc_id ℝ T (show IsSelfAdjoint T from hT)
  calc
    _ = pinv T * cfc (id : ℝ → ℝ) T := by rw [one]
    _ = cfc (id : ℝ → ℝ) T * pinv T := by
      unfold pinv
      rw [← cfc_mul _ _ _ (cont _) (cont _), ← cfc_mul _ _ _ (cont _) (cont _)]
      apply cfc_congr
      exact fun x _ => mul_comm _ _
    _ = _ := by rw [one]

def atom (T A : Mat N) := pinv T * A * pinv T

theorem atom_pos {T A : Mat N} (hA : A.PosSemidef) : (atom T A).PosSemidef := by
  have h := hA.mul_mul_conjTranspose_same (pinv T)
  rwa [(pinv_hermitian T).eq] at h

def resolution (T : Mat N) (hT : T.IsHermitian)
    (F : I → Mat N) (pos : ∀ i, (F i).PosSemidef)
    (total : ∑ i, F i = T * T * (T * T)) : Resolution (vec (T * T)) I where
  e i := vec (atom T (F i))
  total := by
    simp only [atom, vec_sum, ← Matrix.sum_mul, ← Matrix.mul_sum, total]
    have h₁ : pinv T * (T * T) = T := by rw [← mul_assoc, pinv_commute hT, pinv_id hT]
    have h₂ : T * T * pinv T = T := by rw [mul_assoc, ← pinv_commute hT, ← mul_assoc, pinv_id hT]
    rw [← mul_assoc (pinv T), h₁, mul_assoc, h₂]
  positive i j := inner_pos (atom_pos (pos i)) (atom_pos (pos j))

def prob (A : Mat N) : ℝ := A.trace.re
def mean (A O : Mat N) : ℝ := (A * O).trace.re / prob A
def varSum (F : I → Mat N) (O : Mat N) : ℝ :=
  ∑ i, ((F i * (O * O)).trace.re - prob (F i) * (mean (F i) O)^2)

variable {T : Mat N} (hT : T.IsHermitian)
    (F : I → Mat N) (pos : ∀ i, (F i).PosSemidef)
    (total : ∑ i, F i = T * T * (T * T))

include hT pos total in
theorem pull_back (i : I) (O : Mat N) :
    ⟪vec (atom T (F i)), vec (T * O * T)⟫ = (F i * O).trace.re := by
  rw [inner_trace, (atom_pos (T := T) (pos i)).isHermitian.eq, ← mul_assoc,
      trace_mul_cycle, ← mul_assoc]
  rw [show T * atom T (F i) * T = F i from support hT F pos total i]

theorem mass_trace (i : I) :
    mass (resolution T hT F pos total) i = prob (F i) := by
  simpa only [mul_one] using pull_back hT F pos total i 1

theorem calibration_trace (O : Mat N) :
    Calibrated (resolution T hT F pos total) (vec (T * O * T)) (fun i => mean (F i) O) := by
  intro i
  rw [mass_trace]
  change ⟪vec (atom T (F i)), vec (T * O * T)⟫ = prob (F i) * mean (F i) O
  rw [pull_back hT F pos total i O, mean]
  by_cases zero : prob (F i) = 0
  · have tr : (F i).trace = 0 := by
      exact Complex.ext zero (Complex.nonneg_iff.mp (pos i).trace_nonneg).2.symm
    rw [zero, zero_mul, (pos i).trace_eq_zero_iff.mp tr]
    simp
  · exact (mul_div_cancel₀ _ zero).symm

omit [DecidableEq N] in
/-- The skew-information correction is half the squared Hilbert–Schmidt
norm of a commutator. -/
theorem skew {S O : Mat N} (hS : S.IsHermitian) (hO : O.IsHermitian) :
    (S * O * (S * O)).trace.re ≤ (S * S * (O * O)).trace.re := by
  have h := (Complex.nonneg_iff.mp
    (posSemidef_conjTranspose_mul_self (S * O - O * S)).trace_nonneg).1
  rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, hS.eq, hO.eq,
    sub_mul, mul_sub, mul_sub, trace_sub, trace_sub, trace_sub] at h
  have a : (O*S*(S*O)).trace = (S*S*(O*O)).trace := by
    rw [mul_assoc O, trace_mul_comm O]
    simp only [mul_assoc]
  have b : (S*O*(O*S)).trace = (S*S*(O*O)).trace := by
    rw [← mul_assoc (S*O), trace_mul_comm _ S]
    simp only [mul_assoc]
  have c : (O*S*(O*S)).trace = (S*O*(S*O)).trace := by
    rw [mul_assoc O, trace_mul_comm O]
    simp only [mul_assoc]
  rw [a, b, c] at h
  simp only [Complex.sub_re] at h
  linarith

omit [DecidableEq N] in
include hT in
theorem observable_norm {O : Mat N} (hO : O.IsHermitian) :
    ‖vec (T * O * T)‖^2 = (T*T * O * (T*T * O)).trace.re := by
  rw [← real_inner_self_eq_norm_sq, inner_trace, conjTranspose_mul, conjTranspose_mul,
      hT.eq, hO.eq, ← mul_assoc, ← mul_assoc, trace_mul_cycle]
  simp only [mul_assoc]

theorem variance_bound {O : Mat N} (hO : O.IsHermitian) :
    errorSq (resolution T hT F pos total) (vec (T * O * T)) (fun i => mean (F i) O)
    ≤ varSum F O := by
  simp only [errorSq, moment, mass_trace, observable_norm hT hO, varSum,
    Finset.sum_sub_distrib, ← Complex.re_sum, ← trace_sum, ← Matrix.sum_mul, total]
  exact sub_le_sub (skew ((hT.commute_iff hT).mp (Commute.refl T)) hO) (le_refl _)

include hT in
theorem pinv_square : pinv (T * T) = pinv T * pinv T := by
  have cont : ContinuousOn (fun x : ℝ => x⁻¹) (spectrum ℝ T) :=
    T.finite_real_spectrum.continuousOn _
  unfold pinv
  rw [← sq T, ← cfc_comp_pow (fun x : ℝ => x⁻¹) 2 T ((T.finite_real_spectrum.image _).continuousOn _)
    (show IsSelfAdjoint T from hT), ← cfc_mul _ _ _ cont cont]
  apply cfc_congr
  intro x _
  exact (inv_pow x 2).symm.trans (sq _)

/-- S is the positive square root of ρ. The spectral inverse is zero on
the kernel. This joint distribution does not depend on any observable. -/
def joint (S A B : Mat N) : ℝ := (A * pinv S * B * pinv S).trace.re

theorem weight_trace (G : J → Mat N) (gpos : ∀ j, (G j).PosSemidef)
    (gtotal : ∑ j, G j = T * T * (T * T)) (i : I) (j : J) :
    weight (resolution T hT F pos total) (resolution T hT G gpos gtotal) i j =
      joint (T*T) (F i) (G j) := by
  change ⟪vec (atom T (F i)), vec (atom T (G j))⟫ = _
  rw [inner_trace, (atom_pos (T := T) (pos i)).isHermitian.eq]
  unfold atom joint
  rw [pinv_square hT]
  rw [mul_assoc (pinv T) (F i), mul_assoc (pinv T) (F i * pinv T), trace_mul_comm (pinv T)]
  simp only [mul_assoc]

omit [DecidableEq N] in
theorem unit_total (norm : (∑ i, F i).trace = 1) (h : ∑ i, F i = T * T * (T * T))
    (herm : T.IsHermitian) : ‖vec (T * T)‖ = 1 := by
  have s : ‖vec (T * T)‖^2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_trace, conjTranspose_mul, herm.eq, ← h, norm]
    rfl
  nlinarith [norm_nonneg (vec (T * T))]

/-- Uniformly for all finite lists of Hermitian record observables, the
same nonnegative coupling matches the conditional means. -/
theorem density_matching (G : J → Mat N) (gpos : ∀ j, (G j).PosSemidef)
    (same : ∑ j, G j = ∑ i, F i) (norm : (∑ i, F i).trace = 1)
    (positive : ∀ i, (F i).PosSemidef) :
    let S := CFC.sqrt (∑ i, F i)
    let π := fun i j => joint S (F i) (G j)
    (∀ i j, 0 ≤ π i j) ∧ (∑ i, ∑ j, π i j) = 1 ∧
    (∀ i, ∑ j, π i j = prob (F i)) ∧ (∀ j, ∑ i, π i j = prob (G j)) ∧
    ∀ O : K → Mat N, (∀ k, (O k).IsHermitian) →
      √(∑ k, ∑ i, ∑ j, π i j * (mean (F i) (O k) - mean (G j) (O k))^2) ≤
      √(∑ k, varSum F (O k)) + √(∑ k, varSum G (O k)) := by
  intro S π
  let T := CFC.sqrt S
  have ts : T * T = S := CFC.sqrt_mul_sqrt_self _ (CFC.sqrt_nonneg _)
  have herm : T.IsHermitian := (CFC.sqrt_nonneg _).posSemidef.isHermitian
  have fourth : ∑ i, F i = T * T * (T * T) := by
    have ps : 0 ≤ ∑ i, F i := Finset.sum_nonneg fun i _ => (positive i).nonneg
    rw [ts]
    exact (CFC.sqrt_mul_sqrt_self _ ps).symm
  have eqG := same.trans fourth
  let D := resolution T herm F positive fourth
  let E := resolution T herm G gpos eqG
  have posxy (i : I) (j : J) : 0 ≤ ⟪D.e i, E.e j⟫ :=
    inner_pos (atom_pos (positive i)) (atom_pos (gpos j))
  have law := coupling D E (unit_total F norm fourth herm) posxy
  simp only [D, E, weight_trace, mass_trace, ts] at law
  refine ⟨law.1, law.2.1, law.2.2.1, law.2.2.2, ?_⟩
  intro O ho
  have bound := matching D E (fun k => vec (T * O k * T))
    (fun k i => mean (F i) (O k)) (fun k j => mean (G j) (O k))
    (fun k => calibration_trace herm F positive fourth (O k))
    (fun k => calibration_trace herm G gpos eqG (O k))
  simp only [cost, D, E, weight_trace, ts] at bound
  exact bound.trans (add_le_add
    (Real.sqrt_le_sqrt (Finset.sum_le_sum fun k _ => variance_bound herm F positive fourth (ho k)))
    (Real.sqrt_le_sqrt (Finset.sum_le_sum fun k _ => variance_bound herm G gpos eqG (ho k))))

end QuantumMatching
