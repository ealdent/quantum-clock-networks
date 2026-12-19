import Init

/-!
The finite product-of-projections estimate in Theorem 7.

The geometric interface records elementary metric facts, nearest-point
projection and Pythagoras. In Hilbert space use d(x,y) = ‖x-y‖, mass(x)=‖x‖²
and at s use the orthogonal projector onto the rotated answer space.
All inequalities below work over any linearly ordered field.

The analytic interpolation input to interpolationLoss is
  1 ≤ 2 ∑ w(s) f(s),  ∑ w(s) ≤ D.
Here f bounds the absolute response at the selected nodes, w is the
absolute interpolation weight, and D can be taken to be C^N in the paper.
The interpolation remainder, derivative and spacing estimates are separate
analytic arguments. Repeated sampling nodes in the product are allowed.
-/
namespace ClockProjection
open Lean.Grind
attribute [local instance] Semiring.natCast

variable {R : Type} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R]
  [Std.IsLinearOrder R] [OrderedRing R]

/-- Scalar facts used of a family of projections labelled by S on vectors V. -/
structure Geometry (R V S : Type) [Field R] [LE R] where
  d : V → V → R
  mass : V → R
  p : S → V → V
  nonneg : ∀ x y, 0 ≤ d x y
  diagonal : ∀ x, d x x = 0
  triangle : ∀ x y z, d x z ≤ d x y + d y z
  nearest : ∀ s x y, d x (p s x) ≤ d x (p s y)
  pythagoras : ∀ s x, mass x = (d x (p s x))^2 + mass (p s x)

variable {V S : Type} (g : Geometry R V S)

def jumps (v : V) : List S → List R
  | [] => []
  | s :: ss => g.d v (g.p s v) :: jumps (g.p s v) ss

def squares (xs : List R) : R := (xs.map (fun x => x^2)).sum

omit [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R] in
theorem jumpCount (v : V) (ss : List S) : (jumps g v ss).length = ss.length := by
  induction ss generalizing v with
  | nil => rfl
  | cons s ss ih => simp only [jumps, List.length_cons, ih]

/-- The loss of squared norm telescopes over the projected vectors. -/
theorem loss (v : V) (ss : List S) :
    squares (jumps g v ss) = g.mass v - g.mass (ss.foldl (fun x s => g.p s x) v) := by
  induction ss generalizing v with
  | nil => simp only [jumps, squares, List.map_nil, List.sum_nil, List.foldl_nil]; grind
  | cons s ss ih =>
    have h := ih (g.p s v)
    have h' := g.pythagoras s v
    simp only [jumps, squares, List.map_cons, List.sum_cons, List.foldl_cons] at h ⊢
    grind

theorem lengthNonnegative (v : V) (ss : List S) : 0 ≤ (jumps g v ss).sum := by
  induction ss generalizing v with
  | nil => simp only [jumps, List.sum_nil]; grind
  | cons s ss ih =>
    have h := ih (g.p s v)
    have h' := g.nonneg v (g.p s v)
    rw [jumps, List.sum_cons]
    grind

/-- A single node in the product is close to the starting point whenever
    the total path length is small. The variable x permits a prefix. -/
theorem nodeDistance (v x : V) (ss : List S) (s : S) (hm : s ∈ ss) :
    g.d x (g.p s x) ≤ g.d x v + (jumps g v ss).sum := by
  induction ss generalizing v with
  | nil => simp at hm
  | cons u ss ih =>
    rw [jumps, List.sum_cons]
    have ht := g.triangle x v (g.p u v)
    rcases List.mem_cons.mp hm with e | h
    · subst u
      have h1 := g.nearest s x v
      have h2 := lengthNonnegative g (g.p s v) ss
      grind
    · have h1 := ih (g.p u v) h
      grind

theorem squareMono {x y : R} (hx : 0 ≤ x) (h : x ≤ y) : x^2 ≤ y^2 := by
  have h1 := OrderedRing.mul_le_mul_of_nonneg_left h hx
  have h2 := OrderedRing.mul_le_mul_of_nonneg_right h (show 0 ≤ y by grind)
  grind

theorem shifted (xs : List R) (a : R) :
    2 * a * xs.sum ≤ squares xs + ↑xs.length * a^2 := by
  induction xs with
  | nil => simp only [squares, List.map_nil, List.sum_nil, List.length_nil,
      Semiring.natCast_zero]; grind
  | cons x xs ih =>
    have hs : 0 ≤ (x-a)^2 := OrderedRing.sq_nonneg
    simp only [squares, List.map_cons, List.sum_cons, List.length_cons,
      Semiring.natCast_succ] at ih ⊢
    grind

theorem castNonnegative (n : Nat) : (0:R) ≤ ↑n := by
  induction n with
  | zero => rw [Semiring.natCast_zero]; grind
  | succ i ih => rw [Semiring.natCast_succ]; grind

theorem cauchy (xs : List R) : xs.sum^2 ≤ ↑xs.length * squares xs := by
  have hn : (0:R) ≤ ↑xs.length := castNonnegative _
  by_cases ht : (↑xs.length:R) = 0
  · cases xs with
    | nil => simp only [List.sum_nil, List.length_nil, Semiring.natCast_zero]; grind
    | cons x xs =>
      have hnn : (0:R) ≤ ↑xs.length := castNonnegative _
      rw [List.length_cons, Semiring.natCast_succ] at ht
      grind
  · let a := xs.sum / (↑xs.length:R)
    have ha : a * ↑xs.length = xs.sum := by
      dsimp [a]
      rw [Field.div_eq_mul_inv, Semiring.mul_assoc, CommSemiring.mul_comm _ (↑xs.length:R),
        Field.mul_inv_cancel ht, Semiring.mul_one]
    have h := OrderedRing.mul_le_mul_of_nonneg_left (shifted xs a) hn
    rw [← ha] at h ⊢
    grind

/-- Squared path length ≤ number of projections times lost squared norm. -/
theorem pathBound (v : V) (ss : List S) :
    (jumps g v ss).sum^2 ≤
      ↑ss.length * (g.mass v - g.mass (ss.foldl (fun x s => g.p s x) v)) := by
  have h := cauchy (jumps g v ss)
  rw [jumpCount, loss] at h
  exact h

theorem residualBound (v : V) (ss : List S) (s : S) (hm : s ∈ ss) :
    (g.d v (g.p s v))^2 ≤
      ↑ss.length * (g.mass v - g.mass (ss.foldl (fun x s => g.p s x) v)) := by
  have h := nodeDistance g v v ss s hm
  rw [g.diagonal, Semiring.add_comm 0, Semiring.add_zero] at h
  have h1 := squareMono (g.nonneg _ _) h
  have h2 := pathBound g v ss
  grind

theorem weightedBound (samples : List S) (w f : S → R) (L : R)
    (h : ∀ s ∈ samples, 0 ≤ w s ∧ f s ≤ L) :
    (samples.map (fun s => w s * f s)).sum ≤ (samples.map w).sum * L := by
  induction samples with
  | nil => simp only [List.map_nil, List.sum_nil]; grind
  | cons u us ih =>
    obtain ⟨hw, hf⟩ := h u (by simp)
    have h1 := OrderedRing.mul_le_mul_of_nonneg_left hf hw
    have h2 := ih (fun s hs => h s (List.mem_cons_of_mem _ hs))
    simp only [List.map_cons, List.sum_cons]
    grind

/-- Interpolation forces a loss of at least 1/(4rD²) for each unit vector.
    The product has r = ss.length projections; samples can use a subset. -/
theorem interpolationLoss (v : V) (hv : g.mass v = 1) (ss samples : List S)
    (w f : S → R) (D : R)
    (hnodes : ∀ s ∈ samples, s ∈ ss ∧ 0 ≤ w s ∧ f s ≤ g.d v (g.p s v))
    (hweights : (samples.map w).sum ≤ D)
    (hinterp : 1 ≤ 2 * (samples.map (fun s => w s * f s)).sum) :
    1 ≤ 4 * D^2 * ↑ss.length * (1 - g.mass (ss.foldl (fun x s => g.p s x) v)) := by
  have hbound := weightedBound samples w f (jumps g v ss).sum (by
    intro s hs
    obtain ⟨hm, hw, hf⟩ := hnodes s hs
    have he := nodeDistance g v v ss s hm
    rw [g.diagonal, Semiring.add_comm 0, Semiring.add_zero] at he
    exact ⟨hw, by grind⟩)
  have hwt := OrderedRing.mul_le_mul_of_nonneg_right hweights (lengthNonnegative g v ss)
  have hsq := squareMono (show (0:R) ≤ 1 by grind)
    (show (1:R) ≤ 2 * D * (jumps g v ss).sum by grind)
  have hpath := OrderedRing.mul_le_mul_of_nonneg_left (pathBound g v ss)
    (show 0 ≤ (2*D)^2 from OrderedRing.sq_nonneg)
  rw [hv] at hpath
  grind
end ClockProjection
