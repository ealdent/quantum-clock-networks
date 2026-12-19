import Std
/-!
A comparison Hamiltonian as simultaneous linear constraints on amplitudes.
This file proves the exact common kernel for any linear map on a program,
over any field. Inner products and conversion of kernels to energies are
not assumed in the kernel result. The final section checks scalar estimates.
-/
open Lean.Grind Std
namespace Comparator

variable {R P F : Type} [Field F]

def act (basis : List P) (T : R → P → F) (x : P → F) (i : R) :=
  (basis.map fun j => T i j * x j).sum

theorem linear_scale (basis : List P) (T : R → P → F) (x : P → F) (c : F) (i : R) :
    act basis T (fun p => c*x p) i = c * act basis T x i := by
  induction basis with
  | nil => simp [act, Semiring.mul_zero]
  | cons a b ih =>
    simp only [act,List.map_cons,List.sum_cons] at *
    rw [ih]
    grind

def pins (x : P → F) (w : R → P → F) : Prop :=
  ∀ i p q, w i p * x q = w i q * x p

def symmetric (basis : List P) (T : R → P → F) (w : R → P → F) : Prop :=
  ∀ i j, act basis T (w i) j = act basis T (w j) i

theorem rank_one {x : P → F} {w : R → P → F} (p : P) (hp : x p ≠ 0)
    (h : pins x w) : ∃ z : R → F, ∀ i a, w i a = z i * x a := by
  refine ⟨fun i => w i p / x p, ?_⟩
  intro i a
  have e := h i a p
  grind

theorem proportional {z y : R → F} (b : R) (h : y b ≠ 0)
    (eq : ∀ i j, z i * y j = z j * y i) : ∃ c, ∀ i, z i = c * y i := by
  refine ⟨z b/y b,?_⟩
  intro i
  have e := eq i b
  grind

theorem kernel (basis : List P) (T : R → P → F) (x : P → F)
    (p : P) (b : R) (hp : x p ≠ 0) (hb : act basis T x b ≠ 0)
    (w : R → P → F) :
    pins x w ∧ symmetric basis T w ↔
      ∃ c : F, ∀ i a, w i a = c * act basis T x i * x a := by
  constructor
  · rintro ⟨h,g⟩
    obtain ⟨z,hz⟩ := rank_one p hp h
    have e (i : R) : w i = fun a => z i * x a := funext (hz i)
    have sy (i j : R) : z i * act basis T x j = z j * act basis T x i := by
      have u := g i j
      rw [e i,e j,linear_scale,linear_scale] at u
      exact u
    obtain ⟨c,hc⟩ := proportional b hb sy
    exact ⟨c,fun i a => by rw [hz,hc]⟩
  · rintro ⟨c,h⟩
    constructor
    · intro i a d
      rw [h,h]
      grind
    · intro i j
      have e (l : R) : w l = fun a => c * act basis T x l * x a := funext (h l)
      rw [e i,e j,linear_scale,linear_scale]
      grind

/-- Coordinate form of the program-line condition derived by changing one
local index at a time. Covers input programs with zero components. -/
theorem pin_all {V A : Type} [DecidableEq V] (L : List V) (full : ∀ i, i ∈ L)
    (x : (V → A) → F) (f : (V → A) → F)
    (base : V → A)
    (h : ∀ i (u : V → A), ∃ t : F,
        let v := fun j => if j = i then base j else u j
        f u = t * f v ∧ x u = t * x v) :
    ∀ u, f u * x base = f base * x u := by
  suffices ∀ (M : List V) (u : V → A), (∀ j, u j ≠ base j → j ∈ M) →
      f u * x base = f base * x u from
    fun u => this L u (fun j _ => full j)
  intro M
  induction M with
  | nil =>
    intro u d
    have e : u = base := by
      funext j
      apply Classical.byContradiction
      intro ne
      exact List.not_mem_nil (d j ne)
    rw [e]
  | cons i l ih =>
    intro u d
    let v := fun j => if j = i then base j else u j
    have dv : ∀ j, v j ≠ base j → j ∈ l := by
      intro j ne
      by_cases k : j=i
      · simp [v,k] at ne
      · have no : u j ≠ base j := by simpa [v,k] using ne
        simpa [k] using d j no
    obtain ⟨t,ht⟩ := h i u
    have red : f u = t * f v ∧ x u = t * x v := ht
    rw [red.1,red.2,Semiring.mul_assoc,ih v dv]
    grind

#print axioms linear_scale
#print axioms rank_one
#print axioms proportional
#print axioms kernel
#print axioms pin_all
end Comparator

namespace Estimates
open Lean.Grind Std
variable {F : Type} [Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F]

theorem nonneg (x : F) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact OrderedRing.mul_nonneg h h
  · have u : 0 ≤ -x := by grind
    have e := OrderedRing.mul_nonneg u u
    grind

/-- Compression gamma on the pinned subspace, energy at least b^2 on
its complement, and sqrt(J)-norm bound t on the fixed tests there. -/
theorem compression (g a b e t : F) (pin : a+b*b=1) (g0 : 0 ≤ g)
    (tri : g*a ≤ (e+t*b)^2) :
    g ≤ (1+t*t+g)*(e*e+b*b) := by
  have h := nonneg (b-t*e)
  have j := OrderedRing.mul_nonneg g0 (nonneg e)
  have eq : (1+t*t+g)*(e*e+b*b)-g =
      ((e+t*b)^2-g*a)+(b-t*e)^2+g*(e*e) := by grind
  grind

/-- Two independent copies of a zero sector, with no matrix element
between them, cannot be a simple minimum. -/
theorem cut (a b : F) (ha : 0 ≤ a) (hb : 0 ≤ b) (zero : a+b=0) :
    a=0 ∧ b=0 := by grind

theorem partial_gap (err gap width : F) (hw : 0 ≤ width)
    (bound : gap ≤ width*(1-(1-err)^2)) :
    gap ≤ 2*width*err := by
  have z := OrderedRing.mul_nonneg hw (nonneg err)
  grind

/-- On a bipartite complete graph the cross-edge Dirichlet form
equals these two half-variances plus a between-group term. -/
theorem variance {Y : Type} [CommRing Y] (p q a b v w : Y) :
    q*(v+p*a*a)+p*(w+q*b*b)-2*p*a*q*b =
    q*v+p*w+p*q*(a-b)^2 := by grind

theorem group_gap (p q v w d k : F)
    (pk : k ≤ p) (qk : k ≤ q) (u : k ≤ 1)
    (v0 : 0 ≤ v) (w0 : 0 ≤ w) (d0 : 0 ≤ d) :
    k*(v+w+d) ≤ q*v + p*w + d := by
  have a : 0 ≤ (q-k)*v := OrderedRing.mul_nonneg (by grind) (by grind)
  have b : 0 ≤ (p-k)*w := OrderedRing.mul_nonneg (by grind) (by grind)
  have c : 0 ≤ (1-k)*d := OrderedRing.mul_nonneg (by grind) (by grind)
  grind

theorem center_floor (a b c t : F) (ta : t ≤ a) (atop : a ≤ 1-t)
    (tb : t ≤ b) (btop : b ≤ 1-t) (tc : t ≤ c) (ctop : c ≤ 1-t) :
    t*(1-t) ≤ a*b*c+(1-a)*(1-b)*(1-c) := by
  by_cases e : 1 ≤ a+b
  · have h : 0 ≤ (a-t)*(b-t) := OrderedRing.mul_nonneg (by grind) (by grind)
    have j : 0 ≤ (a+b-1)*(c-t) := OrderedRing.mul_nonneg (by grind) (by grind)
    have z : 0 ≤ (1-t-a)*(1-t-b) := OrderedRing.mul_nonneg (by grind) (by grind)
    grind
  · have h : 0 ≤ (a-t)*(b-t) := OrderedRing.mul_nonneg (by grind) (by grind)
    have j : 0 ≤ (1-a-b)*(1-t-c) := OrderedRing.mul_nonneg (by grind) (by grind)
    grind
#print axioms nonneg
#print axioms compression
#print axioms cut
#print axioms partial_gap
#print axioms variance
#print axioms group_gap
#print axioms center_floor
end Estimates
