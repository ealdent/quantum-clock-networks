import ClockFlow.Census
import Mathlib.Tactic.FieldSimp

/-! A real variational bound for one simultaneous test. r includes the
magnitude of the imaginary calibration. The comparison uses all subsets
only in a pole-free *parameter condition*, not as measured settings. -/
noncomputable section
namespace ClockFlow.Envelope
open Finset Complex

def wedge (u v : ℂ) : ℝ := u.re*v.im - u.im*v.re
def dot (u v : ℂ) : ℝ := u.re*v.re + u.im*v.im
def sq (u : ℂ) : ℝ := u.re^2 + u.im^2

theorem wedge_self (x : ℂ) : wedge x x = 0 := by unfold wedge; ring
theorem wedge_swap (x y : ℂ) : wedge x y = -wedge y x := by unfold wedge; ring
theorem wedge_add (x y z : ℂ) : wedge (x+y) z = wedge x z + wedge y z := by
  simp [wedge]; ring
theorem wedge_add_right (x y z : ℂ) : wedge x (y+z) = wedge x y + wedge x z := by
  simp [wedge]; ring
theorem sq_pos (x : ℂ) : 0 ≤ sq x := by unfold sq; positivity
theorem dot_shift (u x y : ℂ) (r : ℝ) :
    dot (u + I*r*x) y = dot u y + r*wedge x y := by simp [dot,wedge]; ring

variable {P : Type*} {r : P → ℝ}

def wave (r : P → ℝ) (s : Finset P) := ∏ i ∈ s, (1 + I*(r i))
def limit (r : P → ℝ) (s : Finset P) : ℝ := (wave r s).im / (wave r s).re

structure Safe (r : P → ℝ) : Prop where
  positive : ∀ i, 0 < r i
  regular : ∀ s, 0 < (wave r s).re

section
variable [DecidableEq P] {s : Finset P} {i : P}
theorem advance (h : Safe r) (ne : i ∉ s) :
    0 < 1-r i*limit r s ∧ limit r (insert i s)*(1-r i*limit r s) = r i+limit r s := by
  have he : wave r (insert i s) = (1 + I*r i)*wave r s := prod_insert ne
  have h1 := h.regular s
  have h2 := h.regular (insert i s)
  have pos : 0 < 1 - r i*limit r s := by
    have eq : (1 - r i*limit r s)*(wave r s).re = (wave r (insert i s)).re := by
      rw [he]
      simp [limit]
      field_simp
    exact pos_of_mul_pos_left (eq.symm ▸ h2) h1.le
  refine ⟨pos, ?_⟩
  simp only [limit]
  field_simp
  rw [he]
  simp
  ring
end

/-- Completing the square for adjoining the first site. -/
theorem square_completion (x u : ℂ) {R T M : ℝ} (hr : 0 < R)
    (hs : 0 < 1-R*T) (hm : M*(1-R*T) = R+T) :
    R*(2*dot u x - sq x) + T*sq (u + I*R*x) ≤ M*sq u := by
  apply le_of_mul_le_mul_left _ hs
  have e : (1-R*T) * (M*sq u) -
      (1-R*T) * (R*(2*dot u x - sq x) + T*sq (u + I*R*x)) =
      R*sq (((1-R*T : ℝ) : ℂ)*x - (1-I*T)*u) := by
    simp [sq,dot]
    linear_combination (u.re^2+u.im^2)*hm
  exact sub_nonneg.mp (e.symm ▸ (mul_nonneg hr.le (sq_pos _)))

def envelope (r : P → ℝ) (x : P → ℂ) (s : Finset P) (u : ℂ) : ℝ :=
  (∑ i ∈ s, r i*(2*dot u (x i)-sq (x i))) +
  ∑ i ∈ s, ∑ j ∈ s, r i*r j*|wedge (x i) (x j)|

/-- Flip into the right half-plane, keeping its upper boundary ray. -/
def north (z : ℂ) := if z.re < 0 ∨ (z.re = 0 ∧ z.im < 0) then -z else z

theorem north_side (z : ℂ) :
    0 ≤ (north z).re ∧ ((north z).re = 0 → 0 ≤ (north z).im) := by
  unfold north
  split
  · simp only [neg_re,neg_im]
    constructor <;> grind
  · constructor <;> grind

theorem north_re (z : ℂ) : (north z).re = |z.re| := by
  unfold north
  rw [abs_eq_max_neg]
  split
  · rw [neg_re]; grind
  · grind

theorem north_sq (z : ℂ) : sq (north z) = sq z := by
  unfold north
  split <;> simp [sq]

theorem north_wedge (x y : ℂ) :
    |wedge (north x) (north y)| = |wedge x y| := by
  have a (u v : ℂ) : wedge (-u) v = -wedge u v := by simp [wedge]; ring
  have b (u v : ℂ) : wedge u (-v) = -wedge u v := by simp [wedge]; ring
  unfold north
  split <;> split <;> simp [a,b]

/-- A first direction exists after folding. A zero vector is harmless. -/
theorem first_dir (y : P → ℂ) (s : Finset P) (hs : s.Nonempty)
    (side : ∀ i, 0 ≤ (y i).re ∧ ((y i).re = 0 → 0 ≤ (y i).im)) :
    ∃ i ∈ s, ∀ j ∈ s, 0 ≤ wedge (y i) (y j) := by
  let v := s.filter fun i => 0 < (y i).re
  by_cases hv : v.Nonempty
  · obtain ⟨i,hi,least⟩ := v.exists_min_image (fun j => (y j).im/(y j).re) hv
    obtain ⟨ins,pi⟩ := mem_filter.mp hi
    refine ⟨i,ins,fun j hj => ?_⟩
    rcases (side j).1.eq_or_lt with e | pj
    · rw [wedge, ← e, mul_zero, sub_zero]
      exact mul_nonneg pi.le ((side j).2 e.symm)
    · have h := (div_le_div_iff₀ pi pj).mp (least j (mem_filter.mpr ⟨hj,pj⟩))
      exact sub_nonneg.mpr (by rwa [mul_comm (y i).re])
  obtain ⟨i,hi⟩ := hs
  have iz : ∀ j ∈ s, (y j).re = 0 := by
    intro j hj
    exact le_antisymm (le_of_not_gt fun e => hv ⟨j,mem_filter.mpr ⟨hj,e⟩⟩) (side j).1
  exact ⟨i,hi,fun j hj => by simp [wedge,iz i hi,iz j hj]⟩


theorem insert_envelope [DecidableEq P] (y : P → ℂ) {s : Finset P} {i : P}
    (ne : i ∉ s) (before : ∀ j ∈ s, 0 ≤ wedge (y i) (y j)) (u : ℂ) :
    envelope r y (insert i s) u =
    r i*(2*dot u (y i) - sq (y i)) + envelope r y s (u + I*r i*y i) := by
  let f j k := r j*r k*|wedge (y j) (y k)|
  have pair : ∀ j, f j i = f i j := by
    intro j
    unfold f
    rw [wedge_swap (y j), abs_neg, mul_comm (r j)]
  have off : f i i = 0 := by simp [f,wedge_self]
  have e : ∑ j ∈ insert i s, ∑ k ∈ insert i s, f j k =
      2*(∑ j ∈ s, f i j) + ∑ j ∈ s, ∑ k ∈ s, f j k := by
    simp only [sum_insert ne, off, zero_add, sum_add_distrib, pair]
    ring
  have a : ∑ j ∈ s, r j*(2*dot (u + I*r i*y i) (y j) - sq (y j)) =
      (∑ j ∈ s, r j*(2*dot u (y j) - sq (y j))) + 2*(∑ j ∈ s, f i j) := by
    rw [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro j hj
    rw [dot_shift]
    unfold f
    rw [abs_of_nonneg (before j hj)]
    ring
  unfold envelope
  rw [e, sum_insert ne, a]
  ring

/-- No enumeration of orientations. Take off a smallest slope, apply
the scalar completion, and recurse on the remaining weight budget. -/
theorem envelope_bound (h : Safe r) (y : P → ℂ)
    (side : ∀ i, 0 ≤ (y i).re ∧ ((y i).re = 0 → 0 ≤ (y i).im)) (s : Finset P) (u : ℂ) :
    envelope r y s u ≤ limit r s * sq u := by
  classical
  induction s using Finset.strongInductionOn generalizing u with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with e | m
    · subst s; simp [envelope,limit,wave]
    obtain ⟨i,hi,first⟩ := first_dir y s m side
    have e := erase_ssubset hi
    have b := ih (s.erase i) e (u + I*r i*y i)
    have a := advance h (notMem_erase i s)
    rw [insert_erase hi] at a
    have step := insert_envelope (r := r) y (notMem_erase i s)
      (fun j hj => first j (mem_of_mem_erase hj)) u
    rw [insert_erase hi] at step
    rw [step]
    exact (add_le_add le_rfl b).trans
      (square_completion (y i) u (h.positive i) a.1 a.2)

end ClockFlow.Envelope
