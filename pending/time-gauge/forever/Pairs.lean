import Bracket
import Mathlib.Analysis.InnerProductSpace.Calculus

/- Waves with two levels each: a quiet one and one other. This is a field like that of
   electrons or neutrinos, where each pair of opposite momenta is filled or
   empty. The operator d j takes wave j back to its quiet state, and gives zero if it is
   in it. -/
namespace Pairs
open Complex Bracket ContinuousLinearMap

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- Each wave has two levels, and different waves do not disturb each other. -/
structure Two (d : ℕ → F →L[ℂ] F) : Prop where
  zero : ∀ j, d j * d j = 0
  one : ∀ j, star (d j) * d j + d j * star (d j) = 1
  apart : ∀ i j, i ≠ j → Commute (d i) (d j)
  apart' : ∀ i j, i ≠ j → Commute (star (d i)) (d j)

/-- The energy of one wave, with its mean in the quiet state taken out. -/
noncomputable def wave (d : F →L[ℂ] F) (δ : ℂ) (z : ℝ) : F →L[ℂ] F := δ • d + (starRingEnd ℂ δ) • star d + (z : ℂ) • (star d * d)

theorem size {d : F →L[ℂ] F} (o : star d * d + d * star d = 1) (x : F) : ‖d x‖ ^ 2 + ‖star d x‖ ^ 2 = ‖x‖ ^ 2 := by
  have h := congrArg (fun T : F →L[ℂ] F => (inner ℂ x (T x)).re) o
  have h1 : inner ℂ x ((star d * d) x) = inner ℂ (d x) (d x) := by
    change inner ℂ x (star d (d x)) = _; rw [star_eq_adjoint, adjoint_inner_right]
  have h2 : inner ℂ x ((d * star d) x) = inner ℂ (star d x) (star d x) := by
    change inner ℂ x (d (star d x)) = _; rw [star_eq_adjoint, adjoint_inner_left]
  simp only [add_apply, inner_add_right, h1, h2, inner_self_eq_norm_sq_to_K, one_apply, add_re] at h
  exact_mod_cast h

theorem star_norm (d : F →L[ℂ] F) : ‖star d‖ = ‖d‖ := by rw [star_eq_adjoint]; exact LinearIsometryEquiv.norm_map adjoint d

theorem d_le {d : F →L[ℂ] F} (o : star d * d + d * star d = 1) : ‖d‖ ≤ 1 :=
  opNorm_le_bound _ zero_le_one fun x => by
    rw [one_mul]; exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by nlinarith [size o x, sq_nonneg ‖star d x‖])

theorem n_le {d : F →L[ℂ] F} (o : star d * d + d * star d = 1) : ‖star d * d‖ ≤ 1 := by
  refine (norm_mul_le _ _).trans ?_
  rw [star_norm]; exact mul_le_one₀ (d_le o) (norm_nonneg _) (d_le o)

theorem swap_le {d : F →L[ℂ] F} (z : d * d = 0) (o : star d * d + d * star d = 1) : ‖d * star d - star d * d‖ ≤ 1 := by
  have h : star (d * star d - star d * d) * (d * star d - star d * d) = 1 := by
    have z' : star d * star d = 0 := by rw [← star_mul, z, star_zero]
    have e1 : d * star d = 1 - star d * d := eq_sub_of_add_eq' o
    have n2 : star d * d * (star d * d) = star d * d := by
      calc _ = star d * (d * star d) * d := by noncomm_ring
        _ = star d * d - star d * star d * (d * d) := by rw [e1]; noncomm_ring
        _ = _ := by rw [z]; simp
    rw [e1]; simp only [star_sub, star_mul, star_star, star_one]
    calc _ = 1 - 4 • (star d * d) + 4 • (star d * d * (star d * d)) := by noncomm_ring
      _ = 1 := by rw [n2]; abel
  have := CStarRing.norm_star_mul_self (x := d * star d - star d * d)
  rw [h] at this
  have one : ‖(1 : F →L[ℂ] F)‖ ≤ 1 := norm_id_le
  nlinarith [norm_nonneg (d * star d - star d * d)]

/-- A wave that falls back to its quiet state. -/
theorem br_d {d : F →L[ℂ] F} (z : d * d = 0) (o : star d * d + d * star d = 1) (δ : ℂ) (t : ℝ) :
    br d (wave d δ t) = (starRingEnd ℂ δ) • (d * star d - star d * d) + (t : ℂ) • d := by
  have h : d * (star d * d) = d := by
    calc _ = d * (star d * d + d * star d) - d * d * star d := by noncomm_ring
      _ = d := by rw [o, z]; simp
  have h' : star d * d * d = 0 := by rw [mul_assoc, z, mul_zero]
  unfold br wave
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, z, h, h', smul_zero, zero_add, add_zero]
  module

/-- The number of waves that are not quiet. -/
theorem br_n {d : F →L[ℂ] F} (z : d * d = 0) (o : star d * d + d * star d = 1) (δ : ℂ) (t : ℝ) :
    br (star d * d) (wave d δ t) = (starRingEnd ℂ δ) • star d - δ • d := by
  have z' : star d * star d = 0 := by rw [← star_mul, z, star_zero]
  have h : d * (star d * d) = d := by
    calc _ = d * (star d * d + d * star d) - d * d * star d := by noncomm_ring
      _ = d := by rw [o, z]; simp
  have h2 : star d * d * star d = star d := by
    calc _ = star d * (star d * d + d * star d) - star d * star d * d := by noncomm_ring
      _ = star d := by rw [o, z']; simp
  have h3 : star d * d * d = 0 := by rw [mul_assoc, z, mul_zero]
  have h4 : star d * (star d * d) = 0 := by rw [← mul_assoc, z', zero_mul]
  unfold br wave
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, h, h2, h3, h4, smul_zero, zero_add, add_zero]
  module

variable {d : F →L[ℂ] F} {δ : ℂ} {t u v : ℝ}

omit [CompleteSpace F] in
theorem smul_le {T : F →L[ℂ] F} (h : ‖T‖ ≤ 1) {c : ℂ} {u : ℝ} (hc : ‖c‖ ≤ u) : ‖c • T‖ ≤ u := by
  rw [norm_smul]; exact (mul_le_of_le_one_right (norm_nonneg _) h).trans hc

theorem conj_le (h : ‖δ‖ ≤ u) : ‖starRingEnd ℂ δ‖ ≤ u := by rwa [RCLike.norm_conj]
theorem real_le (h : |t| ≤ v) : ‖(t : ℂ)‖ ≤ v := by rwa [norm_real]

theorem wave_le (o : star d * d + d * star d = 1) (h1 : ‖δ‖ ≤ u) (h2 : |t| ≤ v) : ‖wave d δ t‖ ≤ 2 * u + v := by
  have s1 : ‖star d‖ ≤ 1 := by rw [star_norm]; exact d_le o
  have := norm_add₃_le (a := δ • d) (b := (starRingEnd ℂ δ) • star d) (c := (t : ℂ) • (star d * d))
  unfold wave; linarith [smul_le (d_le o) h1, smul_le s1 (conj_le h1), smul_le (n_le o) (real_le h2)]

theorem br_d_le (z : d * d = 0) (o : star d * d + d * star d = 1) (h1 : ‖δ‖ ≤ u) (h2 : |t| ≤ v) : ‖br d (wave d δ t)‖ ≤ u + v := by
  rw [br_d z o]
  exact (norm_add_le _ _).trans (add_le_add (smul_le (swap_le z o) (conj_le h1)) (smul_le (d_le o) (real_le h2)))

theorem br_n_le (z : d * d = 0) (o : star d * d + d * star d = 1) (h1 : ‖δ‖ ≤ u) : ‖br (star d * d) (wave d δ t)‖ ≤ 2 * u := by
  have s1 : ‖star d‖ ≤ 1 := by rw [star_norm]; exact d_le o
  rw [br_n z o, two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (smul_le s1 (conj_le h1)) (smul_le (d_le o) h1))

#print axioms size
#print axioms swap_le
#print axioms br_d
#print axioms br_n
#print axioms wave_le
#print axioms br_d_le
#print axioms br_n_le
end Pairs
