import MultiLocal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Positive linear functionals on real configuration polynomials

A functional on presentations must take the same value on equal
configuration functions. Positivity is required only on squares.
No measure, topology on the dual, or adjoint relation is used.
-/

noncomputable section
namespace Wheeler
open Poly
variable {Q L : Type}

structure PositiveDual (x : Q → L → ℝ) (ℓ : Poly L → ℝ) : Prop where
  respect : ∀ {F G}, (∀ q, ev (x q) F = ev (x q) G) → ℓ F = ℓ G
  add : ∀ F G, ℓ (.add F G) = ℓ F + ℓ G
  scale : ∀ c F, ℓ (.mul (.lit c) F) = c * ℓ F
  square : ∀ F, 0 ≤ ℓ (.mul F F)

namespace PositiveDual
variable {x : Q → L → ℝ} {ℓ : Poly L → ℝ} (h : PositiveDual x ℓ)
include h

/-- The null space of the square form is an ideal. Test a single
square with its coefficient chosen to give a negative value if the
mixed moment is nonzero. -/
theorem radical (F : Poly L) (hF : ℓ (mul F F) = 0) (G : Poly L) :
    ℓ (mul F G) = 0 := by
  by_contra hn
  let t := -(ℓ (mul G G) + 1) / (2 * ℓ (mul F G))
  have e := h.square (Poly.add (mul (lit t) F) G)
  rw [h.respect (G := Poly.add (mul (lit (t^2)) (mul F F))
    (Poly.add (mul (lit (2*t)) (mul F G)) (mul G G))) (by intro q; simp; ring),
    h.add, h.add, h.scale, h.scale, hF, mul_zero, zero_add] at e
  have hd : 2 * t * ℓ (mul F G) + ℓ (mul G G) = -1 := by
    unfold t
    field_simp
    ring
  rw [hd] at e
  exact (by norm_num : ¬ (0 : ℝ) ≤ -1) e

theorem unit_zero (h₁ : ℓ (lit 1) = 0) : ℓ = 0 := by
  have e : ℓ (mul (lit 1) (lit 1)) = 0 := by rw [h.scale, h₁, mul_zero]
  funext F
  have hh := h.radical (lit 1) e F
  rwa [h.scale, one_mul] at hh

/-- Transfer a linear identity from all configurations to a dual value. -/
theorem combine {T F G : Poly L} {a b : ℝ}
    (e : ∀ q, ev (x q) T = a * ev (x q) F + b * ev (x q) G) :
    ℓ T = a * ℓ F + b * ℓ G := by
  rw [h.respect (G := Poly.add (mul (lit a) F) (mul (lit b) G)) e, h.add, h.scale, h.scale]

end PositiveDual

/-- The real presentation of H + βδ. -/
def Poly.ordered (N : L → L → L) (U : L) (S : L → L) (β : ℝ) (F : Poly L) : Poly L :=
  Poly.add (H N U F) (mul (lit β) (delta S F))

@[simp] theorem Poly.ev_ordered (x : L → ℝ) (N : L → L → L) (U : L) (S : L → L)
    (β : ℝ) (F : Poly L) :
    ev x (ordered N U S β F) = ev x (H N U F) + β * ev x (delta S F) := rfl

namespace PositiveDual
variable {x : Q → L → ℝ} {ℓ : Poly L → ℝ} (h : PositiveDual x ℓ)
include h

/-- Once V is null, two normal tests suffice. Their insertions are
V W² and W². The potential may be arbitrary. Only the rate of V is
needed for the first-order correction. -/
theorem two_normal_tests (N : L → L → L) (U : L) (S : L → L) (β : ℝ) (V W : L)
    (hV : ℓ (mul (atom V) (atom V)) = 0)
    (hVW : ∀ q, x q (N V W) = -3 / 16 * x q W)
    (hWW : ∀ q, x q (N W W) = -3 / 32)
    (hS : ∀ q, x q (S V) = 3 / 2 * x q V)
    (h₁ : ℓ (ordered N U S β (mul (atom V) (mul (atom W) (atom W)))) = 0)
    (h₂ : ℓ (ordered N U S β (mul (atom W) (atom W))) = 0) :
    ℓ = 0 := by
  let w2 := mul (atom W) (atom W)
  let A := Poly.add (ordered N U S β w2) (mul (lit (β * (3 / 2))) w2)
  have first : ℓ (ordered N U S β (mul (atom V) w2)) =
      (3 / 4) * ℓ w2 + 1 * ℓ (mul (atom V) A) := by
    apply h.combine
    intro q
    simp only [A, w2, ev_ordered, ev_H, ev_kin_mul, ev_kin_atom, ev_gamma_mul_right,
      ev_gamma_atom_atom, ev_mul, ev_atom, ev_add, ev_lit, ev_delta_mul, ev_delta_atom,
      hS, hVW]
    ring
  rw [h.radical _ hV A, mul_zero, add_zero] at first
  have hW : ℓ (mul (atom W) (atom W)) = 0 := by
    change ℓ w2 = 0
    exact (mul_eq_zero.mp (first.symm.trans h₁)).resolve_left (by norm_num)
  let B := Poly.add (mul (atom U) (atom W)) (mul (lit (2 * β)) (atom (S W)))
  have second : ℓ (ordered N U S β w2) =
      (3 / 16) * ℓ (lit 1) + 1 * ℓ (mul (atom W) B) := by
    apply h.combine
    intro q
    simp only [B, w2, ev_ordered, ev_H, ev_kin_mul, ev_kin_atom, ev_gamma_atom_atom,
      ev_mul, ev_atom, ev_add, ev_lit, ev_delta_mul, ev_delta_atom, hWW]
    ring
  rw [h.radical _ hW B, mul_zero, add_zero] at second
  exact h.unit_zero ((mul_eq_zero.mp (second.symm.trans h₂)).resolve_left (by norm_num))

#print axioms radical
#print axioms unit_zero
#print axioms combine
#print axioms two_normal_tests
end PositiveDual
end Wheeler
