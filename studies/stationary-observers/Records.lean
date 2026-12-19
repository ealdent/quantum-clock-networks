import Std

/-!
Consequences of a finite-range Hamiltonian for redundant records.
The spectral theorem, commutator norm estimates and orthogonality of quantum
vectors are written arguments. The lemmas here cover the finite arithmetic:
separation, taper, energy-ratio counting with arbitrary error weights,
and the variational scalar optimization for a binary program.
-/

open Lean.Grind Std
namespace RecordCapacity

/-- Positive ramp supports enlarged by k for Hamiltonian action do not meet. -/
theorem separate {x y k t d : Nat}
    (dist : d ≤ x + y) (far : 2*t + 4*k ≤ d)
    (hx : x < 2*k + t) (hy : y < 2*k + t) : False := by omega

/-- Even different record strings within a term's block cannot meet distinct ramps. -/
theorem one_ramp {x y k t d : Nat}
    (dist : d ≤ x + k + y) (far : 2*t + 4*k ≤ d)
    (hx : x < k + t) (hy : y < k + t) : False := by omega

/-- Integer numerator of the ramp, before division by the positive width t. -/
def taper (k t d : Nat) : Nat := t - (d - k)

theorem plateau {k t d : Nat} (h : d ≤ k) : taper k t d = t := by
  unfold taper
  omega

theorem positive_iff {k t d : Nat} (ht : 0 < t) :
    0 < taper k t d ↔ d < k + t := by
  unfold taper
  omega

theorem lipschitz {k t u x y : Nat} (h : x ≤ y + u) (g : y ≤ x + u) :
    taper k t x ≤ taper k t y + u ∧ taper k t y ≤ taper k t x + u := by
  unfold taper
  omega

/-- Repetition on disjoint blocks. Two words that differ on one full block
of size n cannot both be within e errors there of strings closer than n-2e. -/
theorem repetition {n e k t d : Nat}
    (apart : n ≤ e + d + e) (budget : 2*e + 2*t + 4*k ≤ n) :
    2*t + 4*k ≤ d := by omega

variable {X R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

def moment : List X → (X → R) → R
  | [], _ => 0
  | x::xs, f => f x + moment xs f

/-- All variables indexed by controller words.
p = word mass, e = failure mass, s = squared trial norm, a = spectral cost.
good indicates trial vectors with nonzero norm and acceptable quotient. -/
structure Certificate (p e s a : X → R) (good : X → Bool) (T : R) : Prop where
  pos : 0 < T
  paid : ∀ x, p x ≤ e x + s x
  enonneg : ∀ x, 0 ≤ e x
  anonneg : ∀ x, 0 ≤ a x
  missed : ∀ x, good x = false → s x = 0 ∨ T*s x ≤ a x

variable {p e s a : X → R} {good : X → Bool} {T B M η : R}

theorem point_cost (h : Certificate p e s a good T) (x : X) :
    T*(p x - (if good x then p x else 0) - e x) ≤ a x := by
  have en := h.enonneg x
  have an := h.anonneg x
  have paid := h.paid x
  have ht := h.pos
  cases hg : good x with
  | false =>
    have missed := h.missed x hg
    have mult := OrderedRing.mul_le_mul_of_nonneg_left
      (show p x - 0 - e x ≤ s x by grind) (show 0 ≤ T by grind)
    simp
    rcases missed with heq|hle
    · rw [heq] at mult
      grind
    · grind
  | true =>
    have mult := OrderedRing.mul_nonneg (show 0 ≤ T by grind) en
    simp
    grind

theorem aggregate_cost (h : Certificate p e s a good T) (xs : List X) :
    T*(moment xs p - moment xs (fun x => if good x then p x else 0) -
       moment xs e) ≤ moment xs a := by
  induction xs with
  | nil => simp [moment]; grind
  | cons x xs ih =>
    have c := point_cost h x
    simp only [moment]
    grind

/-- M is an upper bound on the mass of any set as small as the shell rank.
The spectral min-max argument shows that the good words fit in that rank. -/
theorem top_mass (h : Certificate p e s a good T) (xs : List X)
    (sum : moment xs p = 1) (err : moment xs e ≤ η)
    (bound : moment xs a ≤ B)
    (top : moment xs (fun x => if good x then p x else 0) ≤ M) :
    T*(1-η-M) ≤ B := by
  have c := aggregate_cost h xs
  have ht : 0 ≤ T := by have := h.pos; grind
  have m1 := OrderedRing.mul_le_mul_of_nonneg_left
    (show 1-η-M ≤ moment xs p - moment xs (fun x => if good x then p x else 0) -
       moment xs e by grind) ht
  grind

theorem shell_cost {ε β L : R}
    (h : Certificate p e s a good (ε*ε)) (xs : List X)
    (sum : moment xs p = 1) (err : moment xs e ≤ η)
    (bound : moment xs a ≤ β*L*L)
    (top : moment xs (fun x => if good x then p x else 0) ≤ M) :
    ε*ε*(1-η-M) ≤ β*L*L :=
  top_mass h xs sum err bound top

theorem ground_cost {ε β C : R}
    (h : Certificate p e s a good ε) (xs : List X)
    (sum : moment xs p = 1) (err : moment xs e ≤ η)
    (bound : moment xs a ≤ β*C)
    (top : moment xs (fun x => if good x then p x else 0) ≤ M) :
    ε*(1-η-M) ≤ β*C :=
  top_mass h xs sum err bound top

theorem perfect_cost (h : Certificate p e s a good T) (xs : List X)
    (sum : moment xs p = 1) (err : moment xs e ≤ 0)
    (bound : moment xs a ≤ 0)
    (top : moment xs (fun x => if good x then p x else 0) ≤ M) :
    1 ≤ M := by
  have c := top_mass h xs sum err bound top
  have ht := h.pos
  by_cases hlt : M < 1
  · have bad := OrderedRing.mul_pos ht (show 0 < 1-(0:R)-M by grind)
    grind
  · grind

/-- The optimized trial has energy budget Q, variance at least v Q². -/
theorem redundancy {Δ v Q V E : R}
    (gap : 0 ≤ Δ) (qpos : 0 < Q)
    (response : v*Q*Q ≤ V)
    (rayleigh : Δ*V ≤ E) (energy : E ≤ Q) :
    Δ*v*Q ≤ 1 := by
  have h := OrderedRing.mul_le_mul_of_nonneg_left response gap
  by_cases bad : 1 < Δ*v*Q
  · have b := OrderedRing.mul_pos (show 0 < Δ*v*Q - 1 by grind) qpos
    grind
  · grind

/-- Relating the trace-distance lower bound to a calibration tolerance.
Actual conditional means u,w and certified target means g,f are all in
the [-1,1] scale for a fixed binary discrimination observable. -/
theorem robust_contrast {u w g f d b c : R}
    (pos : 2*d = g-f) (plus : g-u ≤ 2*b) (minus : w-f ≤ 2*c) :
    2*(d-b-c) ≤ u-w := by grind

#print axioms separate
#print axioms one_ramp
#print axioms plateau
#print axioms positive_iff
#print axioms lipschitz
#print axioms repetition
#print axioms point_cost
#print axioms aggregate_cost
#print axioms top_mass
#print axioms shell_cost
#print axioms ground_cost
#print axioms perfect_cost
#print axioms redundancy
#print axioms robust_contrast
end RecordCapacity
