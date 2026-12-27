import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
Signed finite data, no chronology. A query flips one coordinate by an involution.
A list below enumerates tensor factors. The inverse estimate does not even require
commuting involutions. The physical application uses distinct commuting bit flips.
All mass formulas use l1 (twice total variation on normalized distributions).
-/
noncomputable section
namespace ClockAudit
open Finset
variable {A B : Type} [Fintype A] [Fintype B]

structure Flip (X : Type) where
  act : X → X
  twice : Function.Involutive act

def mass (f : A → ℝ) : ℝ := ∑ a, |f a|
def mix (t : ℝ) (s : Flip A) (f : A → ℝ) (a : A) : ℝ :=
  (1+t)/2 * f a + (1-t)/2 * f (s.act a)

def noise (t : ℝ) : List (Flip A) → (A → ℝ) → A → ℝ
  | [], f => f
  | s :: ss, f => mix t s (noise t ss f)

omit [Fintype A] in
theorem invert (s : Flip A) (f : A → ℝ) (t : ℝ) (a : A) :
    t * f a = (1+t)/2 * mix t s f a - (1-t)/2 * mix t s f (s.act a) := by
  unfold mix
  rw [s.twice a]
  ring

theorem reverse_one {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (s : Flip A) (f : A → ℝ) :
    t * mass f ≤ mass (mix t s f) := by
  let g := mix t s f
  have h : ∀ a, t * |f a| ≤ (1+t)/2 * |g a| + (1-t)/2 * |g (s.act a)| := by
    intro a
    have h1 : 0 ≤ (1+t)/2 := by linarith
    have h2 : 0 ≤ (1-t)/2 := by linarith
    rw [← abs_of_nonneg ht, ← abs_mul, invert, abs_of_nonneg ht]
    have m := abs_sub ((1+t)/2 * g a) ((1-t)/2 * g (s.act a))
    rwa [abs_mul, abs_mul ((1-t)/2), abs_of_nonneg h1, abs_of_nonneg h2] at m
  have hp : (∑ a, |g (s.act a)|) = ∑ a, |g a| :=
    Equiv.sum_comp (s.twice.toPerm) (fun a => |g a|)
  unfold mass
  rw [mul_sum]
  refine (sum_le_sum (fun a _ => h a)).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, hp]
  change _ ≤ ∑ a, |g a|
  exact le_of_eq (by ring)

theorem reverse_all {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (L : List (Flip A)) (f : A → ℝ) :
    t ^ L.length * mass f ≤ mass (noise t L f) := by
  induction L with
  | nil => simp [noise]
  | cons s ss ih =>
    rw [List.length_cons, pow_succ', mul_assoc, noise]
    exact (mul_le_mul_of_nonneg_left ih ht).trans (reverse_one ht ht' s _)

omit [Fintype A] in
theorem parity (t : ℝ) (L : List (Flip A)) (f : A → ℝ)
    (h : ∀ s ∈ L, ∀ a, f (s.act a) = - f a) (a : A) :
    noise t L f a = t ^ L.length * f a := by
  induction L generalizing a with
  | nil => simp [noise]
  | cons s ss ih =>
    have j := ih (fun r hr => h r (List.mem_cons_of_mem _ hr))
    rw [noise, mix, j, j, h s (by simp), List.length_cons, pow_succ]
    ring

theorem parity_sharp {t : ℝ} (ht : 0 ≤ t) (L : List (Flip A)) (f : A → ℝ)
    (h : ∀ s ∈ L, ∀ a, f (s.act a) = - f a) :
    mass (noise t L f) = t ^ L.length * mass f := by
  simp only [mass, parity t L f h, abs_mul, abs_of_nonneg (pow_nonneg ht L.length), mul_sum]

/-- Each row b is a clock answer or an unaltered group of other reports.
    z is the common weight of query a. The applications have sum z = 1. -/
theorem expose {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (L : List (Flip A))
    (d : B → A → ℝ) (z : A → ℝ) (u v : A → B → ℝ) (hz : ∀ a, 0 ≤ z a)
    (law : ∀ a b, noise t L (d b) a = z a * (u a b - v a b)) :
    t ^ L.length * (∑ b, mass (d b)) ≤ ∑ a, z a * mass (fun b => u a b - v a b) := by
  rw [mul_sum]
  refine (sum_le_sum (fun b _ => reverse_all ht ht' L (d b))).trans ?_
  simp only [mass, law, abs_mul, abs_of_nonneg (hz _), mul_sum]
  rw [sum_comm]

theorem detect {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (L : List (Flip A))
    (d : B → A → ℝ) (z : A → ℝ) (u v : A → B → ℝ) (hz : ∀ a, 0 ≤ z a)
    (law : ∀ a b, noise t L (d b) a = z a * (u a b - v a b))
    (h : 0 < ∑ b, mass (d b)) : ∃ a, u a ≠ v a := by
  by_contra! eq
  have r := (mul_pos (pow_pos ht L.length) h).trans_le (expose ht.le ht' L d z u v hz law)
  simp [eq, mass] at r

#print axioms reverse_all
#print axioms parity_sharp
#print axioms expose
#print axioms detect

/- Precisely the interface between the numerical test and the order theorem.
   An experiment presents signed row differences d before reweighting.
   For each assignment a its common normalization z and measured target
   laws u,v are supplied. A difference is counted in the same family of
   contexts. This is a closure assumption on physical operations. -/
variable {V : Type}
abbrev Edges (V : Type) := V → Set V → Prop

def Query (consequence : Prop) : Prop :=
  ∃ (X Y : Type) (_ : Fintype X) (_ : Fintype Y)
    (t : ℝ) (L : List (Flip X)) (d : Y → X → ℝ)
    (z : X → ℝ) (u v : X → Y → ℝ),
    0 < t ∧ t ≤ 1 ∧ (∀ a, 0 ≤ z a) ∧
    (∀ a b, noise t L (d b) a = z a * (u a b - v a b)) ∧
    0 < ∑ b, mass (d b) ∧ (∀ a, u a ≠ v a → consequence)

theorem query_sound {p : Prop} (h : Query p) : p := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, ht, ht', hz, law, diff, r⟩ := h
  obtain ⟨a, h⟩ := detect ht ht' _ _ _ _ _ hz law diff
  exact r a h

def Respects (F : Edges V) (r : V → ℕ) : Prop :=
  ∀ i S, F i S → ∃ j ∈ S, r i < r j

def Restricted (F : Edges V) (D : Set V) : Edges V :=
  fun i S => F i S ∧ ∀ j ∈ S, j ∉ D

variable {F R : Edges V} {D : Set V}

/-- R is the ordinary response family, F uses the clock too.
    For an F-only effect the lab family allows tilts of the D targets.
    All source, target and clock choices occur outside the ordering test. -/
def Coverage (R F : Edges V) (D : Set V) : Prop :=
  (∀ i S, R i S → F i S) ∧
  (∀ i S, F i S → ¬ R i S → Query (F i (S \ D)))

theorem reduce_sources (h : Coverage R F D) (r : V → ℕ) :
    Respects F r ↔ Respects R r ∧ Respects (Restricted F D) r := by
  constructor
  · intro w
    exact ⟨fun i S e => w i S (h.1 i S e), fun i S e => w i S e.1⟩
  rintro ⟨raw, blind⟩ i S e
  by_cases u : R i S
  · exact raw i S u
  have s := query_sound (h.2 i S e u)
  obtain ⟨j,hj,g⟩ := blind i (S \ D) ⟨s, fun _ mem => mem.2⟩
  exact ⟨j,hj.1,g⟩

theorem no_creation (h : Coverage R F Set.univ) (neutral : ∀ i, ¬ F i ∅)
    (i : V) (S : Set V) : F i S ↔ R i S := by
  refine ⟨fun e => ?_, h.1 i S⟩
  by_contra h'
  have u := query_sound (h.2 i S e h')
  exact neutral i (by simpa using u)

noncomputable def first (p : V) (r : V → ℕ) (i : V) : ℕ := by
  classical exact if i = p then 0 else r i + 1

theorem first_inj (p : V) {r : V → ℕ} (inj : Function.Injective r) :
    Function.Injective (first p r) := by
  classical
  intro i j
  by_cases a : i = p <;> by_cases b : j = p <;> simp [first, a, b, inj.eq_iff]

/-- If baseline data carry no cross-lab response then ANY covered site
    can be made first. No permutation of inputs is assumed in Coverage. -/
theorem promote (h : Coverage R F D) (base : ∀ i S, ¬ R i S) {p : V} (hp : p ∈ D)
    {r : V → ℕ} (w : Respects F r) : Respects F (first p r) := by
  classical
  apply (reduce_sources h _).2
  refine ⟨fun i S e => (base i S e).elim, ?_⟩
  intro i S e
  obtain ⟨j,hj,lt⟩ := w i S e.1
  have g : j ≠ p := fun eq => e.2 j hj (eq.symm ▸ hp)
  refine ⟨j,hj,?_⟩
  by_cases k : i = p <;> simp [first,k,g,lt]

def UniqueComparison (F : Edges V) : Prop :=
  ∀ r s : V → ℕ, Function.Injective r → Function.Injective s →
    Respects F r → Respects F s → ∀ i j, r i < r j → s i < s j

theorem at_most_one (h : Coverage R F D) (base : ∀ i S, ¬ R i S)
    {r : V → ℕ} (inj : Function.Injective r) (w : Respects F r)
    (u : UniqueComparison F) {p q : V} (hp : p ∈ D) (hq : q ∈ D) : p = q := by
  classical
  by_contra ne
  have c := u _ _ (first_inj p inj) (first_inj q inj)
    (promote h base hp w) (promote h base hq w) p q (by simp [first, Ne.symm ne])
  simp [first] at c

#print axioms reduce_sources
#print axioms no_creation
#print axioms promote
#print axioms at_most_one
end ClockAudit
