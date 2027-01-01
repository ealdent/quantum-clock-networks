import HalfProfile
import Mathlib.Algebra.Polynomial.Roots

/-! # Extension from positive profiles to the full real test space

A polynomial identity on an open ray is an identity on the line.
Every profile is an explicit difference of two strictly positive
ones. No topology or probability on the space of metrics is needed. -/
noncomputable section
namespace ADM.Quantum.Half
open TorusSpace Wheeler HJ Weight Wheeler.Poly
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 1000000

variable {v : Interaction} {a : L}

def bump (f : R) : R := (f+1)^2 + 1

theorem bump_pos (f : R) : Positive (bump f) := by
  intro x
  rw [bump,map_add,map_pow,map_one]
  positivity

theorem positive_ray {h k : R} (u : Positive h) (w : Positive k) {t : ℝ} (ht : 0 < t) :
    Positive (h+t • k) := by
  intro x
  rw [map_add,map_smul,smul_eq_mul]
  exact add_pos (u x) (mul_pos ht (w x))

def topValue (r : Reference v) {h : R} (hp : Positive h) (a : L) :=
  leading (profile hp r.t) a

theorem topValue_low (r : Reference v) {h : R} (hp : Positive h) (hl : Low a) :
    topValue r hp a = 0 := leading_low hl _

theorem topValue_image (r : Reference v) {h : R} (hp : Positive h) {f : R}
    (he : ofLabel a = ofLabel (generator v f)) :
    topValue r hp a = r.amplitude * avg (f*h) := by
  have e : Eigen a (3/4) := by
    unfold Eigen
    rw [he]
    exact generator_weight v f
  rw [topValue,leading_top e,← ofLabel_eval,he,ofLabel_eval,generator_profile]

theorem topValue_ray (r : Reference v) {h k : R} (u : Positive h) (w : Positive k)
    {t : ℝ} (ht : 0 < t) (ha : Allowed v a) :
    topValue r (positive_ray u w ht) a = topValue r u a + t * topValue r w a := by
  rcases ha with hl | ⟨f,e⟩
  · rw [topValue_low _ _ hl,topValue_low _ _ hl,topValue_low _ _ hl,mul_zero,add_zero]
  · rw [topValue_image _ _ e,topValue_image _ _ e,topValue_image _ _ e,mul_add,
      mul_smul_comm,map_add,map_smul,smul_eq_mul]
    ring

theorem topValue_poly (r : Reference v) {h k : R} (u : Positive h) (w : Positive k)
    {t : ℝ} (ht : 0 < t) {p : Poly L} (hp : Uses (Allowed v) p) :
    ev (topValue r (positive_ray u w ht)) p =
      ev (fun a => topValue r u a + t * topValue r w a) p := by
  induction p with
  | lit => rfl
  | atom => exact topValue_ray r u w ht hp
  | add _ _ ih ik => exact congrArg₂ (·+·) (ih hp.1) (ik hp.2)
  | mul _ _ ih ik => exact congrArg₂ (·*·) (ih hp.1) (ik hp.2)

open Polynomial
private def alongLine (x y : L → ℝ) : Poly L → ℝ[X]
  | .lit r => C r
  | .atom a => C (x a) + X * C (y a)
  | .add p q => alongLine x y p + alongLine x y q
  | .mul p q => alongLine x y p * alongLine x y q

private theorem alongLine_eval (x y : L → ℝ) (t : ℝ) (p : Poly L) :
    (alongLine x y p).eval t = ev (fun a => x a + t*y a) p := by
  induction p with
  | lit => simp [alongLine]
  | atom => simp [alongLine]; ring
  | add _ _ ih ik | mul _ _ ih ik => simp [alongLine,ih,ik]

theorem difference_ok (r : Reference v) {h k : R} (u : Positive h) (w : Positive k) :
    Consistent (Allowed v) (fun a => topValue r u a - topValue r w a) := by
  intro p q hp hq e
  have d : alongLine (topValue r u) (topValue r w) p =
      alongLine (topValue r u) (topValue r w) q := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.Ioi_infinite (0:ℝ)).mono
    intro t ht
    have ht' : 0 < t := ht
    change (alongLine _ _ p).eval t = (alongLine _ _ q).eval t
    rw [alongLine_eval,alongLine_eval,← topValue_poly r u w ht' hp,← topValue_poly r u w ht' hq]
    exact leading_ok v _ hp hq e
  have f := congrArg (Polynomial.eval (-1)) d
  simpa only [alongLine_eval,neg_one_mul,← sub_eq_add_neg] using f

def coordinate (r : Reference v) (h : R) (a : L) :=
  let y := (4 * r.amplitude)⁻¹ • h
  topValue r (bump_pos y) a - topValue r (bump_pos (-y)) a

theorem coordinate_ok (r : Reference v) (h : R) : Consistent (Allowed v) (coordinate r h) :=
  difference_ok r (bump_pos _) (bump_pos _)

theorem coordinate_low (r : Reference v) (h : R) (hl : Low a) : coordinate r h a = 0 := by
  simp only [coordinate,topValue_low _ _ hl,sub_zero]

theorem coordinate_image (r : Reference v) (h : R) {f : R}
    (he : ofLabel a = ofLabel (generator v f)) : coordinate r h a = avg (f*h) := by
  have e (x : R) : bump x - bump (-x) = (4:ℝ) • x := by
    rw [Algebra.smul_def,show (4:ℝ) = 1+1+1+1 by norm_num,map_add,map_add,map_add,map_one]
    unfold bump
    ring
  simp only [coordinate,topValue_image _ _ he]
  rw [← mul_sub,← map_sub,← mul_sub,e,smul_smul,mul_smul_comm,map_smul,smul_eq_mul]
  have hn := r.nonzero
  field_simp

#print axioms topValue_image
#print axioms topValue_ray
#print axioms difference_ok
#print axioms coordinate_ok
#print axioms coordinate_low
#print axioms coordinate_image
end ADM.Quantum.Half
