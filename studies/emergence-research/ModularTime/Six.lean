import ModularTime.Delayed

/-! At the ceiling a fixed delayed-label decoder needs all six balanced
response patterns. Group outcomes by the pattern they implement. -/
namespace ModularTime.Swap
open Finset Real
noncomputable section

abbrev Tag := Fin 3 × Bool

def mask (i : Fin 3) (b : Bool) (k : Outcome) : ℝ :=
  bit b * (if i = 0 then bit k.1 * bit k.2 else if i = 1 then bit k.2 else bit k.1)

/-- Four balanced signs are exactly one of three nonconstant characters
or its negative. The table is read as ++, --, -+, +-. -/
theorem balanced (u v w t : Bool) (h : bit u + bit v + bit w + bit t = 0) :
    ∃ i : Fin 3, ∀ k, mask i u k =
      if k.1 then (if k.2 then bit u else bit t) else (if k.2 then bit w else bit v) := by
  have cases3 : (v = u ∧ w = !u ∧ t = !u) ∨
      (v = !u ∧ w = u ∧ t = !u) ∨ (v = !u ∧ w = !u ∧ t = u) := by
    cases u <;> cases v <;> cases w <;> cases t <;> norm_num [bit] at h <;> decide
  rcases cases3 with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · refine ⟨0, ?_⟩
    rintro ⟨x,y⟩
    cases x <;> cases y <;> cases v <;> norm_num [mask,bit]
  · refine ⟨1, ?_⟩
    rintro ⟨x,y⟩
    cases x <;> cases y <;> cases w <;> norm_num [mask,bit]
  · refine ⟨2, ?_⟩
    rintro ⟨x,y⟩
    cases x <;> cases y <;> cases t <;> norm_num [mask,bit,show (2:Fin 3) ≠ 0 by decide,show (2:Fin 3) ≠ 1 by decide]

def component (g : Tag) (i : Fin 3) : ℝ := if g.1 = i then bit g.2 else 0

variable {Y : Type*} [Fintype Y] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem masses (p : Y → ℝ) (g : Y → Tag) (i : Fin 3)
    (first : ∑ y, component (g y) i * p y = 0)
    (second : ∑ y, (component (g y) i)^2 * p y = 1/3) (b : Bool) :
    ∑ y, (if g y = (i,b) then p y else 0) = 1/6 := by
  have h (y : Y) : (if g y = (i,b) then p y else 0) =
      ((component (g y) i)^2 * p y + bit b * (component (g y) i * p y))/2 := by
    by_cases e : (g y).1 = i
    · cases b <;> cases u : (g y).2 <;> simp [component, Prod.ext_iff, e, u, bit]
    · simp [component, Prod.ext_iff, e]
  simp_rw [h]
  rw [← sum_div, sum_add_distrib, ← mul_sum, second, first]
  ring

/-- The three slots are x, Ax, Bx. In the output direct sum each is
√3 times the corresponding signed component of the contrast vector. -/
theorem six (g : Y → Tag) (c : Y → V) (v : Fin 3 → Y → V)
    (rel : ∀ i y, v i y = (√3 * component (g y) i) • c y)
    (mass : ∀ i, ∑ y, ‖v i y‖^2 = 1)
    (center : ∀ i, ∑ y, inner ℝ (c y) (v i y) = 0) :
    6 ≤ Fintype.card Y ∧ ∀ k, ∑ y, (if g y = k then ‖c y‖^2 else 0) = 1/6 := by
  have one (k : Tag) : ∑ y, (if g y = k then ‖c y‖^2 else 0) = 1/6 := by
    obtain ⟨i,b⟩ := k
    apply masses (fun y => ‖c y‖^2) g i _ _ b
    · have z := center i
      simp_rw [rel, real_inner_smul_right, real_inner_self_eq_norm_sq, mul_assoc,
        ← mul_sum] at z
      exact (mul_eq_zero.mp z).resolve_left (by positivity)
    · have h := mass i
      simp only [rel, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
        sq_sqrt (by norm_num : (0:ℝ) ≤ 3), mul_assoc, ← mul_sum] at h
      linarith
  have sur : Function.Surjective g := by
    intro k
    by_contra! h
    have e := one k
    simp [h] at e
  have bound := Fintype.card_le_of_surjective g sur
  exact ⟨by simpa [Tag] using bound, one⟩

end
end ModularTime.Swap
