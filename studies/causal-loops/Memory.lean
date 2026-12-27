import Init

/-!
Finite scalar part of the memory bound, independent of the operator model.
An edge vector has one entry per link, of either sign. At least one entry is
zero in each component. The missing link may depend on the component.
The weights form an arbitrary finite probability law. The mean of the sum
of the entries suffices, even if their individual means have not been fixed.

The statements use any linearly ordered field through Lean's core classes.
No integral, infinite mixture, or implication from a causal model to a
missing entry is assumed proved in this file.
-/

namespace Bootstrap.Memory
open Lean.Grind
attribute [local instance] Semiring.natCast

variable {R : Type} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R]
  [Std.IsLinearOrder R] [OrderedRing R]

def squares (ys : List R) : R := (ys.map (fun y => y ^ 2)).sum

theorem positiveDenominator (n : Nat) (hn : n ≥ 2) : (0:R) < ↑n - 1 := by
  obtain ⟨m, hm⟩ : ∃ m, n = m + 1 + 1 := ⟨n - 2, by omega⟩
  have h : (0:R) ≤ ↑m := by
    clear hm hn
    induction m with
    | zero => rw [Semiring.natCast_zero]; grind
    | succ i ih => rw [Semiring.natCast_succ]; grind
  rw [hm, Semiring.natCast_succ, Semiring.natCast_succ]
  grind

theorem shiftedNonnegative (ys : List R) (a : R) :
    0 ≤ squares ys - 2 * a * ys.sum + ↑ys.length * a ^ 2 := by
  induction ys with
  | nil => simp only [squares, List.map_nil, List.sum_nil, List.length_nil,
                     Semiring.natCast_zero]; grind
  | cons y ys ih =>
    have hs : 0 ≤ (y - a) ^ 2 := OrderedRing.sq_nonneg
    simp only [squares, List.map_cons, List.sum_cons, List.length_cons,
      Semiring.natCast_succ] at ih ⊢
    grind

/-- Removing one zero improves the coefficient from n to n−1. -/
theorem withMissingEdge (ys : List R) (hz : 0 ∈ ys) (a : R) :
    2 * a * ys.sum ≤ squares ys + (↑ys.length - 1) * a ^ 2 := by
  induction ys with
  | nil => simp at hz
  | cons y ys ih =>
    rw [List.mem_cons] at hz
    have h := shiftedNonnegative ys a
    have hs : 0 ≤ (y - a) ^ 2 := OrderedRing.sq_nonneg
    simp only [squares, List.map_cons, List.sum_cons, List.length_cons,
      Semiring.natCast_succ] at ih h ⊢
    rcases hz with hy | hz
    · subst y; grind
    · have h' := ih hz
      grind

private theorem optimize (x m t : R) (ht : 0 < t)
    (h : ∀ a, 2 * a * x ≤ m + t * a ^ 2) :
    x ^ 2 ≤ t * m := by
  let a := x / t
  have ha : a * t = x := by
    have hne : t ≠ 0 := by grind
    dsimp [a]
    rw [Field.div_eq_mul_inv, Semiring.mul_assoc, CommSemiring.mul_comm _ t,
      Field.mul_inv_cancel hne, Semiring.mul_one]
  have h1 := OrderedRing.mul_le_mul_of_nonneg_left (h a) (show 0 ≤ t by grind)
  rw [← ha] at h1 ⊢
  grind

/-- Cauchy inequality for a single component. -/
theorem component (ys : List R) (hn : ys.length ≥ 2) (hz : 0 ∈ ys) :
    ys.sum ^ 2 ≤ (↑ys.length - 1) * squares ys :=
  optimize _ _ _ (positiveDenominator _ hn) (withMissingEdge ys hz)

/-- Each component is a pair consisting of its weight and its edge vector. -/
def mean (cs : List (R × List R)) (f : List R → R) : R :=
  (cs.map (fun c => c.1 * f c.2)).sum

def admissible (cs : List (R × List R)) (n : Nat) : Prop :=
  ∀ c ∈ cs, 0 ≤ c.1 ∧ c.2.length = n ∧ 0 ∈ c.2

/-- Apply the same shift to every component before optimizing. -/
theorem weightedShift (cs : List (R × List R)) (n : Nat)
    (hc : admissible cs n) (a : R) :
    2 * a * mean cs List.sum ≤ mean cs squares +
      (↑n - 1) * a ^ 2 * mean cs (fun _ => 1) := by
  induction cs with
  | nil => simp only [mean, List.map_nil, List.sum_nil]; grind
  | cons c cs ih =>
    obtain ⟨hw, hlen, hz⟩ := hc c (by simp)
    have hr := ih (fun c' hm => hc c' (List.mem_cons_of_mem _ hm))
    have h := withMissingEdge _ hz a
    rw [hlen] at h
    have h1 := OrderedRing.mul_le_mul_of_nonneg_left h hw
    simp only [mean, List.map_cons, List.sum_cons] at hr ⊢
    grind

/-- Sharp second-moment cost for finite mixtures of missing-edge vectors. -/
theorem memoryCost (cs : List (R × List R)) (n : Nat) (ε : R)
    (hn : n ≥ 2) (hc : admissible cs n)
    (hmass : mean cs (fun _ => 1) = 1)
    (hmean : mean cs List.sum = ↑n * ε) :
    (↑n : R) ^ 2 * ε ^ 2 ≤ (↑n - 1) * mean cs squares := by
  have h := optimize (↑n * ε) (mean cs squares) (↑n - 1) (positiveDenominator _ hn)
    (by
      intro a
      have hw := weightedShift cs n hc a
      rw [hmass, hmean, Semiring.mul_one] at hw
      exact hw)
  grind

/-- Component-wise sum of squares around the common marginal mean. -/
def dispersion (ε : R) (ys : List R) : R :=
  squares (ys.map (fun y => y - ε))

theorem expandDispersion (ys : List R) (ε : R) :
    dispersion ε ys = squares ys - 2 * ε * ys.sum + ↑ys.length * ε ^ 2 := by
  induction ys with
  | nil => simp only [dispersion, squares, List.map_nil, List.sum_nil,
      List.length_nil, Semiring.natCast_zero]; grind
  | cons y ys ih =>
    simp only [dispersion, squares, List.map_cons, List.sum_cons, List.length_cons,
      Semiring.natCast_succ] at ih ⊢
    grind

theorem weightedDispersion (cs : List (R × List R)) (n : Nat) (ε : R)
    (hc : admissible cs n) :
    mean cs (dispersion ε) = mean cs squares - 2 * ε * mean cs List.sum +
      ↑n * ε ^ 2 * mean cs (fun _ => 1) := by
  induction cs with
  | nil => simp only [mean, List.map_nil, List.sum_nil]; grind
  | cons c cs ih =>
    have hr := ih (fun c' hm => hc c' (List.mem_cons_of_mem _ hm))
    have h := expandDispersion c.2 ε
    rw [(hc c (by simp)).2.1] at h
    simp only [mean, List.map_cons, List.sum_cons] at hr ⊢
    rw [h, hr]
    grind

/-- Lower bound on the sum of variances when all edge means equal ε.
    The same bound on dispersion needs only the mean of the sum. -/
theorem varianceCost (cs : List (R × List R)) (n : Nat) (ε : R)
    (hn : n ≥ 2) (hc : admissible cs n)
    (hmass : mean cs (fun _ => 1) = 1)
    (hmean : mean cs List.sum = ↑n * ε) :
    ↑n * ε ^ 2 ≤ (↑n - 1) * mean cs (dispersion ε) := by
  have h := memoryCost cs n ε hn hc hmass hmean
  rw [weightedDispersion cs n ε hc, hmass, hmean]
  grind

end Bootstrap.Memory
