import ClockFlow.GroundState
import ClockFlow.MeterModes

/-! Equality of static charge labels in the projection is equivalent
to compensation of each transfer by its register reading. -/
noncomputable section
namespace ClockFlow.GroundRelation
open Matrix Finset Meter Flux
variable {I L J : Type*} {e : I → ℝ} {f : L → ℝ} {d : J → ℝ}

theorem sum_charge {X Y : Matrix J I ℂ} (a : Across e d X) (b : Across e d Y) :
    Across e d (X+Y) := by
  intro j i h
  by_contra n
  exact h (by rw [add_apply,a.entry n,b.entry n,add_zero])

theorem scale_charge {X : Matrix J I ℂ} (a : Across e d X) (c : ℂ) :
    Across e d (c • X) := by
  intro j i h
  by_contra n
  exact h (by rw [smul_apply,a.entry n,smul_zero])

theorem charged_flip [DecidableEq J] {G : Obs J} (a : Across d d G) :
    Across d d (flipSide G) := (scale_charge a 2).sub (Across.one d)

variable [Fintype I] [DecidableEq I] {K : L → Obs I}

omit [DecidableEq I] in
theorem charged_plane {X Y : Matrix J I ℂ} (x : Across e d X) (y : Across e d Y) :
    Across d d (plane X Y) := scale_charge ((sum_charge x y).mul (sum_charge x y).adjoint) _

theorem charged_code (s : Simple e f K) :
    Across (total e (zeroCost f)) (total e (zeroCost f)) (code K) :=
  charged_plane (initial e f) (carried s)

variable [Fintype L] [DecidableEq L]

theorem equivalence (h : Complete K) :
    Across (total e (zeroCost f)) (total e (zeroCost f)) (code K) ↔ Simple e f K := by
  refine ⟨fun a => ?_,charged_code⟩
  have t : Across e (total e (zeroCost f)) (partner (code K) (blank I L)) :=
    (charged_flip a).mul (initial e f)
  rw [code,recover (images h)] at t
  exact fun l i j n => t (some l,i) j n

omit [Fintype I] [Fintype L] [DecidableEq L] in
theorem slice_charge {v : L → ℂ} {q : ℝ} (s : ∀ l, v l ≠ 0 → f l = q) (e : I → ℝ) :
    Across (fun i => q+e i) (total e f) (port I v) := by
  rintro ⟨l,i⟩ j a
  by_cases n : v l = 0
  · simp [port,n] at a
  by_cases t : i=j
  · subst i
    exact congrArg (· + e j) (s l n)
  simp [port,t] at a

theorem compensated {G : Obs (L × I)} {v : L → ℂ} {q : ℝ}
    (a : Across (total e f) (total e f) G) (s : ∀ l, v l ≠ 0 → f l = q) :
    Simple e (fun l => f l-q) (fibre (partner G (port I v))) := by
  have t := (charged_flip a).mul (slice_charge s e)
  intro l i j n
  have k : f l+e i = q+e j := t (l,i) j n
  linarith

end ClockFlow.GroundRelation
