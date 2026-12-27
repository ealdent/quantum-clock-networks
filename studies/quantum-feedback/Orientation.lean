import Std
/-! Finite Bell records. The ordered-field arguments start at the
mixed-moment identity. The operator compression lemma is abstracted
to two commuting maps. No Hilbert space formalism is postulated. -/
namespace Orientation
open Lean.Grind Std
variable {F : Type} [Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F]

theorem pair_law (a b u p : F) (h : p = a*u + b*u - u*u) :
    2*p = (2*a-u)*u + u*(2*b-u) := by grind

theorem positive_residual (r u p : F) (hu : 0 < u) (hp : 0 ≤ p)
    (diag : p = r*u + r*u - u*u) : 0 ≤ 2*r-u := by
  apply Classical.byContradiction
  intro bad
  have h : 0 < u - 2*r := by grind
  have := OrderedRing.mul_pos hu h
  grind

theorem pair_error (h e t b : F) (hh : 0 ≤ h) (he : 0 ≤ e)
    (tie : t = h*(1-e)) (bad : b = (1-h)*e) : t+b ≤ h+e := by
  have := OrderedRing.mul_nonneg hh he
  grind

/-- Correcting an arrow score to give zero uniform average. -/
theorem centering (h a : F) (ha : a*(1-h) = h) :
    h*1 + (1-h)*(-a) = 0 := by grind

/-- Once the three-edge cancellation has been evaluated, bound the
probability of the cyclic event by the three double failures. -/
theorem triangle_error (h e a p z b : F) (pos : 0 ≤ a)
    (scale : a*(1-h) = h) (fail : b ≤ 3*((1-h)*e))
    (cancel : p+z=0) (lower : -(a*b) ≤ z) : p ≤ 3*h*e := by
  have t := OrderedRing.mul_le_mul_of_nonneg_left fail pos
  have v := congrArg (fun w => w*e) scale
  grind

theorem tournament {X : Type} (R : X → X → Prop)
    (asymm : ∀ i j, R i j → ¬R j i)
    (complete : ∀ i j, i ≠ j → R i j ∨ R j i)
    (nocycle : ∀ i j k, R i j → R j k → R k i → False) :
    ∀ i j k, R i j → R j k → R i k := by
  intro i j k hij hjk
  have ne : i ≠ k := by intro e; subst k; exact asymm _ _ hij hjk
  exact (complete _ _ ne).resolve_right (nocycle _ _ _ hij hjk)

/-- Induction over the edges in the signed cycle test on saturated support. -/
def prod (L : List F) : F := L.foldr (· * ·) 1

omit [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F] in
theorem cycle_indicator {X : Type} (xs : List X) (score : X → F)
    (arrow : X → Prop) [DecidablePred arrow]
    (yes : ∀ x ∈ xs, arrow x → score x = 1)
    (no : ∀ x ∈ xs, ¬ arrow x → score x = 0) :
    prod (xs.map score) = if ∀ x ∈ xs, arrow x then 1 else 0 := by
  induction xs with
  | nil => simp [prod]
  | cons a l ih =>
    change score a * prod (l.map score) = _
    rw [ih (fun x g => yes x (List.mem_cons_of_mem _ g))
      (fun x g => no x (List.mem_cons_of_mem _ g))]
    by_cases h : arrow a
    · simp [h, yes a (by simp) h]; grind
    · simp [h, no a (by simp) h]; grind

theorem no_positive_cycle (xs : List F) (hn : ∀ a ∈ xs, 0 ≤ a)
    (hz : xs.sum = 0) : ∀ a ∈ xs, a = 0 := by
  have positive : ∀ l : List F, (∀ a ∈ l, 0 ≤ a) → 0 ≤ l.sum := by
    intro l
    induction l with
    | nil => simp; grind
    | cons b l ih =>
      intro h
      have h1 := h b (by simp)
      have h2 := ih (fun x g => h x (List.mem_cons_of_mem _ g))
      rw [List.sum_cons]
      grind
  induction xs with
  | nil => simp
  | cons b l ih =>
    have h0 := hn b (by simp)
    have h1 := fun a (h : a ∈ l) => hn a (List.mem_cons_of_mem b h)
    have h2 := positive _ h1
    rw [List.sum_cons] at hz
    have t := ih h1 (by grind)
    intro x hx
    rcases List.mem_cons.mp hx with e|e
    · grind
    · exact t x e

/-- Inclusion-exclusion for commuting linear projections on the two
link factors. The reduction to a sum of two spectator spaces is external. -/
theorem two_wires {V : Type} [AddCommGroup V] (L R : V → V) (x y : V)
    (ladd : ∀ a b, L (a+b) = L a + L b)
    (radd : ∀ a b, R (a+b) = R a + R b)
    (comm : ∀ z, L (R z) = R (L z)) (h : L x = x) (k : R y = y)
    (zero : L (R (x+y)) = 0) : x+y = L (x+y) + R (x+y) := by
  rw [radd, ladd, comm x, h, k] at zero
  rw [ladd, radd, h, k, AddCommMonoid.add_assoc, ← AddCommMonoid.add_assoc (L y),
    AddCommMonoid.add_comm (L y) (R x), zero, AddCommMonoid.zero_add]

theorem boundary_weight (s h a b : F) (pa : 2*a = (s-1)*h)
    (pb : 2*b = (s+1)*h) : 4*a*b=(s*s-1)*(h*h) := by
  have t := congrArg (fun x => x*(2*b)) pa
  have u := congrArg (fun x => (s-1)*h*x) pb
  grind

theorem gap_cut (p h gap cost : F) (half : 2*p = 1-h)
    (bound : gap*(p*(1-p)) ≤ cost) : gap*(1-h*h) ≤ 4*cost := by
  have v : 1-h*h = 4*(p*(1-p)) := by grind
  rw [v]
  grind

#print axioms pair_law
#print axioms positive_residual
#print axioms pair_error
#print axioms centering
#print axioms triangle_error
#print axioms tournament
#print axioms cycle_indicator
#print axioms no_positive_cycle
#print axioms two_wires
#print axioms boundary_weight
#print axioms gap_cut
end Orientation
