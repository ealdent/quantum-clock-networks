import ClockFlow.RelativeChoice

/-! Even repeated choices from finite equivariant families of
preparations cannot orient a particular relative side. -/
noncomputable section
namespace ClockFlow.RelativeCode
open Matrix Finset Meter Flux GroundRelation
open scoped ComplexOrder ComplexConjugate
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {X Y : Matrix J I ℂ} {G W : Obs J} {M : Obs I}

abbrev State (J : Type*) := Obs (Bool × J)
def unmarked (V : State J) := ∀ θ, rephase θ V = V

def menu {S : Type*} (A : S → State J → State J) :=
  ∀ s θ, ∃ t, ∀ W, rephase θ (A s W) = A t (rephase θ W)

omit [Fintype J] [DecidableEq J] in
theorem fixed_each {S : Type*} [Fintype S] {V : S → State J} (h : covariant V) (s : S) :
    unmarked (V s) := by
  intro θ
  ext x y : 1
  by_cases n : x.1=y.1
  · simp [rephase,n,Static.phase]
  simp [rephase,finite h s x y n]

omit [Fintype J] [DecidableEq J] in
theorem remains {S : Type*} [Fintype S] {A : S → State J → State J}
    (h : menu A) {V : State J} (u : unmarked V) (s : S) : unmarked (A s V) := by
  apply fixed_each (V:=fun t => A t V) _ s
  intro r θ
  obtain ⟨t,v⟩ := h r θ
  exact ⟨t,by rw [v,u θ]⟩

omit [Fintype J] [DecidableEq J] in
theorem repeat_menu {S : Type*} [Fintype S] {A : S → State J → State J}
    (h : menu A) {V : State J} (u : unmarked V) (xs : List S) :
    unmarked (xs.foldl (fun M s => A s M) V) := by
  induction xs generalizing V with
  | nil => exact u
  | cons s _ ih => exact ih (remains h u s)

theorem rel_half (h : Images X Y) {V : State J} (u : unmarked V) (d : density V) :
    avg V (onlySide (mark (plane X Y)) (side X)) ≤ 1/2 := by
  let T := mark (plane X Y)
  have g := plane_legal h
  have c : covariant (fun _ : Unit => V) := fun _ θ => ⟨(),u θ⟩
  have a := side_balance h (one_lock g (Or.inr (ref_invariant c ())))
  have eq (P : Obs J) : avg (pull T V) P = avg V (onlySide T P) := by
    rw [avg,avg,trace_mul_comm,← prob,trace_mul_comm]
  rw [eq,eq] at a
  have z := (rel_projector g (both_ok h)).1
  have k := avg_le d z
  have r : onlySide T (side X + side Y) = onlySide T (side X) + onlySide T (side Y) := by
    rw [onlySide,onlySide,onlySide,Matrix.mul_add,Matrix.add_mul]
  rw [r,avg_add,← a] at k
  change avg V (onlySide T (side X)) ≤ 1/2
  linarith

theorem no_start {S : Type*} [Fintype S] {A : S → State J → State J}
    (h : Images X Y) (v : menu A) (g : carriedBy (plane X Y) W) (xs : List S) :
    let T := mark (plane X Y)
    let V := xs.foldl (fun M s => A s M) (onlySide T W)
    density V → avg V (onlySide T (side X)) ≤ 1/2 :=
  fun d => rel_half h (repeat_menu v (start_symmetry (plane_legal h) g) xs) d

end ClockFlow.RelativeCode
