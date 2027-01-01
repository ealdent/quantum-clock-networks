import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith

/-! Independent binary phase choices. Finite averaging only. -/
noncomputable section
namespace ClockFlow.Cube
open Finset Real
variable {D : Type*} [DecidableEq D]

abbrev Bits (D : Type*) := D → Bool

def flip (i : D) (x : Bits D) : Bits D := fun j => if i = j then !x j else x j

theorem flip_flip (i : D) (x : Bits D) : flip i (flip i x) = x := by
  funext j
  simp only [flip]
  split_ifs <;> simp

theorem flip_comm (i j : D) (x : Bits D) : flip i (flip j x) = flip j (flip i x) := by
  funext k
  simp only [flip]
  split_ifs <;> rfl

def mix (i : D) (f : Bits D → ℝ) (x : Bits D) := (f x + f (flip i x))/2

def smooth : List D → (Bits D → ℝ) → Bits D → ℝ
  | [], f => f
  | i::l, f => smooth l (mix i f)

def Small (f : Bits D → ℝ) (c : ℝ) : Prop :=
  ∀ i x, |f x - f (flip i x)| ≤ c

theorem mix_small {f : Bits D → ℝ} {c : ℝ} (h : Small f c) (i : D) :
    Small (mix i f) c := by
  intro j x
  rw [mix,mix,flip_comm i j]
  apply abs_le.mpr
  obtain ⟨a,b⟩ := abs_le.mp (h j x)
  obtain ⟨u,v⟩ := abs_le.mp (h j (flip i x))
  constructor <;> linarith

theorem smooth_const (l : List D) (c : ℝ) :
    smooth l (fun _ => c) = fun _ => c := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [smooth, show mix i (fun _ => c) = fun _ => c by funext; unfold mix; ring, ih]

theorem smooth_sum {J : Type*} (s : Finset J) (f : J → Bits D → ℝ) (l : List D) (x : Bits D) :
    smooth l (fun y => ∑ j ∈ s, f j y) x = ∑ j ∈ s, smooth l (f j) x := by
  induction l generalizing f with
  | nil => rfl
  | cons i l ih =>
    have e : mix i (fun y => ∑ j ∈ s, f j y) = fun y => ∑ j ∈ s, mix i (f j) y := by
      funext
      simp only [mix,← sum_div,sum_add_distrib]
    simp only [smooth,e]
    exact ih (fun j => mix i (f j))

theorem kill (l : List D) {i : D} (hi : i ∈ l) (f : Bits D → ℝ)
    (odd : ∀ x, f (flip i x) = -f x) :
    smooth l f = fun _ => 0 := by
  induction l generalizing f with
  | nil => simp at hi
  | cons j l ih =>
    rw [smooth]
    rcases List.mem_cons.mp hi with e|e
    · subst j
      have u : mix i f = fun _ => 0 := by funext; simp [mix,odd]
      rw [u,smooth_const]
    · apply ih e
      intro x
      rw [mix,mix,flip_comm j i,odd,odd]
      ring

theorem tilt (x : ℝ) (h : 0 ≤ x) : sinh x ≤ x * cosh x := by
  let f := fun y : ℝ => y * cosh y - sinh y
  have der (y : ℝ) : HasDerivAt f (y*sinh y) y := by
    convert ((hasDerivAt_id' y).fun_mul (hasDerivAt_cosh y)).sub (hasDerivAt_sinh y) using 1
    ring
  have m : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun y _ => (der y).continuousAt.continuousWithinAt)
      (fun y _ => (der y).differentiableAt.differentiableWithinAt)
    intro y hy
    have a : 0 ≤ y := interior_subset hy
    rw [(der y).deriv]
    exact mul_nonneg a (sinh_nonneg_iff.mpr a)
  have e := m (Set.left_mem_Ici) (Set.mem_Ici.mpr h) h
  simpa [f] using e

theorem binary_mgf (x : ℝ) : cosh x ≤ exp (x^2/2) := by
  suffices ∀ y : ℝ, 0 ≤ y → cosh y ≤ exp (y^2/2) by
    simpa [cosh_abs] using this |x| (abs_nonneg _)
  intro y hy
  let f := fun t : ℝ => cosh t * exp (-(t^2/2))
  have der (t : ℝ) : HasDerivAt f ((sinh t-t*cosh t) * exp (-(t^2/2))) t := by
    convert (hasDerivAt_cosh t).fun_mul ((((hasDerivAt_id' t).fun_pow 2).div_const 2).neg.exp) using 1
    simp only [Pi.neg_apply]
    ring
  have m : AntitoneOn f (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun t _ => (der t).continuousAt.continuousWithinAt)
      (fun t _ => (der t).differentiableAt.differentiableWithinAt)
    intro t ht
    have a : 0 ≤ t := interior_subset ht
    rw [(der t).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (tilt t a)) (exp_pos _).le
  have e := m Set.left_mem_Ici (Set.mem_Ici.mpr hy) hy
  simpa [f,exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)] using e

end ClockFlow.Cube
