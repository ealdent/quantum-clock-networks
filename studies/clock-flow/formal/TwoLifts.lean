import ClockFlow.DriftSum

/-! Inputs of the quantitative theorem. Two measured lifts are
close in integrated square to translations with a small smooth error.
No modulus of continuity or of strict monotonicity of f is assumed. -/
noncomputable section
namespace ClockFlow.Golden
open Finset
variable {a x y r : ℝ} {n j : ℕ}

variable {f : ℝ → ℝ} {D : ℝ}

def residue (T p : ℝ → ℝ) (t y : ℝ) := T y-y-t-p y

structure Lifts (f : ℝ → ℝ) (a r : ℝ) where
  forward : ℝ → ℝ
  reverse : ℝ → ℝ
  p : ℝ → ℝ
  q : ℝ → ℝ
  slow_p : Drift r p
  slow_q : Drift r q
  continuous : Continuous f
  inc : Monotone f
  zero : f 0 = 0
  unit : f 1 = 1
  cap : f (a+1) ≤ 4
  first : ∀ x, forward (f x) = f (x+a)
  second : ∀ x, reverse (f x) = f (x-1)
  mono_p : Monotone forward
  mono_q : Monotone reverse
  hp : Continuous forward
  hq : Continuous reverse
  cp : Continuous p
  cq : Continuous q
  test : energy (fun y => (residue forward p a y)^2 + (residue reverse q (-1) y)^2) ≤ r^10

theorem Size.one (s : Size r) : r^3 ≤ 1 := s.cube.trans (by nlinarith [s.pos,s.small])

theorem Drift.side {p T : ℝ → ℝ} (s : Size r) (d : Drift r p) (m : Monotone T)
    (t x y : ℝ) (l : x ≤ y) : residue T p t x-residue T p t y ≤ 2*(y-x) := by
  have h := d.slow x y
  rw [abs_of_nonpos (sub_nonpos.mpr l)] at h
  unfold residue
  linarith [neg_le_abs (p x-p y),
    mul_le_mul_of_nonneg_right s.one (sub_nonneg.mpr l),m l]

namespace Lifts
variable (l : Lifts f a r)

def H (y : ℝ) := (residue l.forward l.p a y)^2 + (residue l.reverse l.q (-1) y)^2
def noise := branch (residue l.forward l.p a) (residue l.reverse l.q (-1))

theorem budget : Budget r l.H := by
  have h := l.hp
  have k := l.hq
  have u := l.cp
  have v := l.cq
  refine ⟨?_,fun x => add_nonneg (sq_nonneg _) (sq_nonneg _),l.test⟩
  unfold H residue
  fun_prop

theorem spike (s : Size r) (x : ℝ) : Spike l.H (l.noise x) := by
  unfold noise branch
  split
  · exact ⟨l.slow_p.side s l.mono_p a,fun _ => le_add_of_nonneg_right (sq_nonneg _)⟩
  · exact ⟨l.slow_q.side s l.mono_q (-1),fun _ => le_add_of_nonneg_left (sq_nonneg _)⟩

include l in
theorem inside (d : Band a x) : f x ∈ Set.Icc (0:ℝ) 4 :=
  ⟨l.zero ▸ l.inc d.1,(l.inc d.2).trans l.cap⟩

theorem step (x : ℝ) :
    f (turn a x)-turn a x-(f x-x) =
      branch l.p l.q x (f x) + l.noise x (f x) := by
  unfold turn noise branch residue
  split
  · dsimp only; rw [l.first]; ring
  · dsimp only; rw [l.second]; ring

end Lifts
end ClockFlow.Golden
