import Std
/-! Exchangeable quantum sectors. These are finite support and scalar
certificates. Channel realizability, the integral representation, and
the quantum variational gap estimate are proved in the note. -/
open Lean.Grind Std
namespace Branches
variable {F : Type} [Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F]

theorem sq (x : F) : 0 ≤ x*x := by
  by_cases g : 0 ≤ x
  · exact OrderedRing.mul_nonneg g g
  · have h : 0 ≤ -x := by grind
    have := OrderedRing.mul_nonneg h h
    grind

def moment (L : List (F × F)) : F :=
  (L.map (fun p => p.1*(p.2*p.2))).sum

theorem moment_nonneg (L : List (F × F)) (pos : ∀ p ∈ L, 0 < p.1) :
    0 ≤ moment L := by
  induction L with
  | nil => simp [moment]; grind
  | cons a l ih =>
    have h : 0 < a.1 := pos a (by simp)
    have t := OrderedRing.mul_nonneg (show 0 ≤ a.1 by grind) (sq a.2)
    have k := ih (fun p m => pos p (List.mem_cons_of_mem a m))
    simp only [moment,List.map_cons,List.sum_cons] at *
    grind

theorem no_cancellation (L : List (F × F)) (pos : ∀ p ∈ L, 0 < p.1)
    (zero : moment L = 0) : ∀ p ∈ L, p.2 = 0 := by
  induction L with
  | nil => simp
  | cons a l ih =>
    have ps : ∀ p ∈ l, 0 < p.1 := fun p m => pos p (List.mem_cons_of_mem a m)
    have u := moment_nonneg l ps
    have v := pos a (by simp)
    have eq : a.1 * (a.2*a.2) + moment l = 0 := by simpa [moment] using zero
    have nn := OrderedRing.mul_nonneg (show 0 ≤ a.1 by grind) (sq a.2)
    have ta : a.2 = 0 := by
      rcases Field.of_mul_eq_zero (show a.1*(a.2*a.2) = 0 by grind) with h|h
      · grind
      · rcases Field.of_mul_eq_zero h with g|g <;> exact g
    intro p hp
    rcases List.mem_cons.mp hp with g|g
    · rw [g,ta]
    · exact ih ps (by grind) p g

def prod (l : List F) : F := l.foldr (· * ·) 1

/-- A product of nonzero contrasts detects a stalled set. -/
theorem nonzero_product {Y : Type} (L : List Y) (c : Y → F)
    (h : ∀ i ∈ L, c i ≠ 0) : prod (L.map c) ≠ 0 := by
  induction L with
  | nil => simp [prod]; grind
  | cons a l ih =>
    have u := h a (by simp)
    have v := ih (fun i g => h i (List.mem_cons_of_mem a g))
    change c a * prod (l.map c) ≠ 0
    intro z
    rcases Field.of_mul_eq_zero z with e|e <;> contradiction

/-- No cancellation after repeating the same product witness twice. -/
theorem doubled {X Y : Type} (w : X → F) (L : List X) (S : List Y) (c : X → Y → F)
    (pos : ∀ x ∈ L, 0 < w x)
    (test : moment (L.map (fun x => (w x,prod (S.map (c x))))) = 0) :
    ∀ x ∈ L, ∃ i ∈ S, c x i = 0 := by
  have ok : ∀ p ∈ L.map (fun x => (w x,prod (S.map (c x)))), 0 < p.1 := by
    intro p hp
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
    exact pos x hx
  intro x hx
  have eq : prod (S.map (c x)) = 0 :=
    no_cancellation _ ok test _ (List.mem_map_of_mem hx)
  apply Classical.byContradiction
  intro neg
  exact nonzero_product S (c x) (fun i hi e => neg ⟨i,hi,e⟩) eq

/-- Sparse support of one contrast implies persistent covariance.
p is the fraction of active components, v the second moment, m the mean.
cauchy is m^2 ≤ p*v. n is the number of equivalent sites. -/
theorem covariance (n p v m : F) (n0 : 0 ≤ n) (nv : 0 ≤ v)
    (sparse : n*p ≤ n-1) (cauchy : m*m ≤ p*v) :
    m*m ≤ (n-1)*(v-m*m) := by
  have h := OrderedRing.mul_le_mul_of_nonneg_left cauchy n0
  have g := OrderedRing.mul_le_mul_of_nonneg_left sparse nv
  grind

/-- f k is the joint expectation of k successive block averages.
The recurrence comes from the covariance of the first block with
the product of the others. No time ordering is used. -/
def count (n : Nat) : F := match n with
  | 0 => 0
  | k+1 => count k + 1

def pairs (n : Nat) : F := match n with
  | 0 => 0
  | k+1 => pairs k + count k
theorem telescoping (m v : F) (nonneg : 0 ≤ m) (small : m ≤ 1)
    (f : Nat → F) (unit : f 0 = 1)
    (step : ∀ k, m*f k - f (k+1) ≤ count k*v)
    (pen : ∀ k, 0 ≤ pairs k * v) (n : Nat) :
    m^n - f n ≤ pairs n * v := by
  induction n with
  | zero => simp only [pairs,unit]; grind
  | succ k ih =>
    have a := OrderedRing.mul_le_mul_of_nonneg_left ih nonneg
    have b := OrderedRing.mul_le_mul_of_nonneg_left small (pen k)
    have d := step k
    rw [pairs, Semiring.pow_succ]
    grind
#print axioms sq
#print axioms moment_nonneg
#print axioms no_cancellation
#print axioms nonzero_product
#print axioms doubled
#print axioms covariance
#print axioms telescoping
end Branches
