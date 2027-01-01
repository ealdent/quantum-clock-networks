import SliceConePositive
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! # A regular parameter at the first null direction -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Cone
open Pair
variable {ι E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {P : ι → Op E} {r a b : ι → ℝ} {S T : Finset ι} {i j : ι}
  {s t M A B : ℝ}

/-- The scalar controlling the two characteristic directions of one metric. -/
def quad (A B t : ℝ) := (1-t*A)*(1-t*B)

def freq (r a b : ι → ℝ) (t : ℝ) (i : ι) :=
  r i * Real.sqrt (quad (a i) (b i) t)

def symbol (r a b : ι → ℝ) (t : ℝ) (i : ι) :=
  (r i)^2 * (a i - b i)^2 / quad (a i) (b i) t

/-- Four times the contracted bracket against one tilt direction. -/
def LocalLaw (S : Finset ι) (P : ι → Op E) (r a b : ι → ℝ) : Prop :=
  ∀ᶠ t in 𝓝 (0:ℝ), weighted S P (freq r a b t) *
    weighted S P (fun i => symbol r a b t i / freq r a b t i) =
    weighted S P (symbol r a b t)

/-- A projective parameter for tilt, including the case where the extreme
characteristic speed is negative or zero. Only its germ at 1 is geometric. -/
def shiftDen (M s : ℝ) := s^2 + M*(1-s^2)
def angle (M s : ℝ) := (1-s^2)/shiftDen M s

theorem angle_tendsto (M : ℝ) : Tendsto (angle M) (𝓝 1) (𝓝 0) := by
  have hc : ContinuousAt (angle M) 1 := by
    unfold angle shiftDen
    fun_prop (disch := norm_num)
  simpa [ContinuousAt,angle,shiftDen] using hc

/-- Remove the vanishing factor from the square root. -/
def rad (M A B s : ℝ) := (if A = M then 1 else shiftDen (M-A) s) * shiftDen (M-B) s
def core (M A B s : ℝ) := Real.sqrt (rad M A B s)
def left (M A s : ℝ) := if A = M then s else 1
def right (M A s : ℝ) := if A = M then 1 else s

theorem shiftDen_pos (hM : 0 < M) (hs : s ∈ Icc (0:ℝ) 1) : 0 < shiftDen M s := by
  have h : s^2 ≤ 1 := by nlinarith [hs.1,hs.2]
  rcases h.eq_or_lt with e|e
  · simp [shiftDen,e]
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hM (sub_pos.mpr e))

theorem rad_pos (ha : A ≤ M) (hb : B < A) (hs : s ∈ Icc (0:ℝ) 1) :
    0 < rad M A B s := by
  refine mul_pos ?_ (shiftDen_pos (sub_pos.mpr (hb.trans_le ha)) hs)
  split
  · exact one_pos
  · exact shiftDen_pos (sub_pos.mpr (lt_of_le_of_ne ha (by assumption))) hs

theorem core_pos (ha : A ≤ M) (hb : B < A) (hs : s ∈ Icc (0:ℝ) 1) :
    0 < core M A B s := Real.sqrt_pos.mpr (rad_pos ha hb hs)

theorem core_one (M A B : ℝ) : core M A B 1 = 1 := by
  simp [core,rad,shiftDen]

theorem core_sq (ha : A ≤ M) (hb : B < A) (hs : s ∈ Icc (0:ℝ) 1) :
    core M A B s ^ 2 = rad M A B s := Real.sq_sqrt (rad_pos ha hb hs).le

theorem lr (M A s : ℝ) : left M A s * right M A s = s := by
  simp only [left,right]
  split <;> ring

theorem left_pos (M A : ℝ) (hs : 0 < s) : 0 < left M A s := by
  unfold left
  split <;> positivity

theorem quad_eq (hd : shiftDen M s ≠ 0) (A B : ℝ) :
    quad A B (angle M s) = (left M A s)^2 * rad M A B s / (shiftDen M s)^2 := by
  unfold quad angle left rad
  field_simp
  split
  next he => subst A; unfold shiftDen; ring
  next => unfold shiftDen; ring
#print axioms angle_tendsto
#print axioms shiftDen_pos
#print axioms rad_pos
#print axioms core_pos
#print axioms core_one
#print axioms core_sq
#print axioms lr
#print axioms left_pos
#print axioms quad_eq

end Cone

end ADM.Slice
