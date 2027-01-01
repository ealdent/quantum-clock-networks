import Variation
import Contact
import Mathlib.Tactic.LinearCombination

/-!
# First variation at every finite spatial derivative order

The order counts spatial derivatives only. No additional time derivatives
are required. In the inverse-square-root step, differentiating its algebraic
identity in space reduces the remaining proof to a lower spatial order.
-/

noncomputable section
namespace TorusSpace
open Filter Contact
open scoped Topology

def JetVariation (F : ℝ → R) (f : R) : Prop :=
  ∀ is : List (Fin 3), Variation (fun t => partials is (F t)) (partials is f)

namespace JetVariation
variable {F G : ℝ → R} {f g : R} {n : ℕ}

private theorem through_d (i : Fin 3) (is : List (Fin 3)) (a : R) :
    partials (i :: is) a = partials is (chart.d i a) := by
  induction is with
  | nil => rfl
  | cons j is ih =>
    change chart.d i (chart.d j (partials is a)) = chart.d j (partials is (chart.d i a))
    rw [chart.commute]
    exact congrArg (chart.d j) ih

theorem base (h : JetVariation F f) : Variation F f := h []

theorem d (h : JetVariation F f) (i : Fin 3) :
    JetVariation (fun t => chart.d i (F t)) (chart.d i f) := by
  intro is
  simpa only [through_d] using h (i :: is)

theorem const (a : R) : JetVariation (fun _ => a) 0 := by
  intro is
  rw [map_zero]
  exact Variation.const _

theorem line (a b : R) : JetVariation (fun t : ℝ => a + t • b) b := by
  intro is
  simp only [map_add, map_smul]
  exact Variation.line _ _

theorem congr (h : JetVariation F f) (e : F =ᶠ[𝓝 0] G) : JetVariation G f :=
  fun is => (h is).congr (e.mono fun _ ht => congrArg (partials is) ht)

theorem add (h : JetVariation F f) (k : JetVariation G g) :
    JetVariation (fun t => F t + G t) (f + g) := by
  intro is
  simpa only [map_add] using (h is).add (k is)

theorem neg (h : JetVariation F f) : JetVariation (fun t => -F t) (-f) := by
  intro is
  simpa only [map_neg] using (h is).neg

theorem sub (h : JetVariation F f) (k : JetVariation G g) :
    JetVariation (fun t => F t - G t) (f - g) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem smul (h : JetVariation F f) (c : ℝ) : JetVariation (fun t => c • F t) (c • f) := by
  intro is
  simpa only [map_smul] using (h is).smul c

private def Depth (n : ℕ) (F : ℝ → R) (f : R) : Prop :=
  ∀ is : List (Fin 3), is.length ≤ n →
    Variation (fun t => partials is (F t)) (partials is f)

private theorem truncate (h : JetVariation F f) (n : ℕ) : Depth n F f := fun is _ => h is

private theorem Depth.base (h : Depth n F f) : Variation F f := h [] (Nat.zero_le _)

private theorem lift_zero (h : Variation F f) : Depth 0 F f := by
  intro is hi
  have e := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hi)
  subst is
  exact h

private theorem lift_succ (h : Variation F f)
    (k : ∀ i, Depth n (fun t => chart.d i (F t)) (chart.d i f)) : Depth (n+1) F f := by
  intro is hi
  cases is with
  | nil => exact h
  | cons i is =>
    simp only [through_d]
    exact k i is (Nat.le_of_succ_le_succ hi)

private theorem Depth.lower (h : Depth (n+1) F f) : Depth n F f :=
  fun is hi => h is (Nat.le_succ_of_le hi)

private theorem Depth.d (h : Depth (n+1) F f) (i : Fin 3) :
    Depth n (fun t => chart.d i (F t)) (chart.d i f) := by
  intro is hi
  simpa only [through_d] using h (i :: is) (Nat.succ_le_succ hi)

private theorem Depth.change (h : Depth n F f) (e : F =ᶠ[𝓝 0] G) (k : f = g) :
    Depth n G g := by
  subst g
  exact fun is hi => (h is hi).congr (e.mono fun _ ht => congrArg (partials is) ht)

private theorem Depth.add (h : Depth n F f) (k : Depth n G g) :
    Depth n (fun t => F t + G t) (f + g) := by
  intro is hi
  simpa only [map_add] using (h is hi).add (k is hi)

private theorem Depth.smul (h : Depth n F f) (c : ℝ) : Depth n (fun t => c • F t) (c • f) := by
  intro is hi
  simpa only [map_smul] using (h is hi).smul c

private theorem Depth.mul (h : Depth n F f) (k : Depth n G g) :
    Depth n (fun t => F t * G t) (f * G 0 + F 0 * g) := by
  induction n generalizing F G f g with
  | zero => exact lift_zero (h.base.mul k.base)
  | succ n ih =>
    apply lift_succ (h.base.mul k.base)
    intro i
    refine ((ih h.lower (k.d i)).add (ih k.lower (h.d i))).change ?_ ?_
    · exact Eventually.of_forall fun t => (chart.d i).leibniz (F t) (G t) |>.symm
    · simp only [map_add, Derivation.leibniz, smul_eq_mul]
      ring

theorem mul (h : JetVariation F f) (k : JetVariation G g) :
    JetVariation (fun t => F t * G t) (f * G 0 + F 0 * g) :=
  fun is => ((truncate h is.length).mul (truncate k is.length)) is le_rfl

/-- Spatial derivative of an inverse square root, using its defining identity.
    There is no need to assume spatial differentiability of a root operation. -/
theorem spatial_root {A W : R} (eqn : W ^ 2 * A = 1) (i : Fin 3) :
    chart.d i W = ((-1 / 2 : ℝ) • (W ^ 3)) * chart.d i A := by
  have q := congrArg (chart.d i) eqn
  rw [sq, Derivation.leibniz, Derivation.leibniz, Derivation.map_one_eq_zero] at q
  apply eval_ext
  intro x
  have a := congrArg (eval x) q
  have b := congrArg (eval x) eqn
  simp only [smul_eq_mul, map_mul, map_add, map_pow, map_one, map_zero] at a b
  rw [map_mul, map_smul, smul_eq_mul, map_pow]
  linear_combination (eval x W / 2) * a - eval x (chart.d i W) * b

private theorem inv_depth (h : JetVariation F f) (p : ∀ x, 0 < eval x (F 0))
    (e : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x, eval x (G t) = (Real.sqrt (eval x (F t)))⁻¹)
    (n : ℕ) : Depth n G (((-1 / 2 : ℝ) • (G 0 ^ 3)) * f) := by
  have law : ∀ᶠ t in 𝓝 (0 : ℝ), G t ^ 2 * F t = 1 := by
    filter_upwards [h.base.positive p, e] with t hp he
    apply eval_ext
    intro x
    rw [map_mul, map_pow, map_one, he, inv_pow, Real.sq_sqrt (hp x).le,
      inv_mul_cancel₀ (hp x).ne']
  have v := h.base.invSqrt p e
  induction n with
  | zero => exact lift_zero v
  | succ n ih =>
    apply lift_succ v
    intro i
    have cube := ((ih.mul ih).mul ih).smul (-1 / 2)
    refine (cube.mul (truncate (h.d i) n)).change ?_ ?_
    · filter_upwards [law] with t ht
      rw [spatial_root ht, pow_succ, sq]
    · simp only [pow_succ, pow_zero, one_mul, Derivation.leibniz, Derivation.map_smul,
        smul_eq_mul]
      rw [spatial_root law.self_of_nhds]
      simp only [Algebra.smul_def]
      ring

/-- Variation and every finite string of spatial derivatives commute
    for the positive inverse square root. -/
theorem invSqrt (h : JetVariation F f) (p : ∀ x, 0 < eval x (F 0))
    (e : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x, eval x (G t) = (Real.sqrt (eval x (F t)))⁻¹) :
    JetVariation G (((-1 / 2 : ℝ) • (G 0 ^ 3)) * f) :=
  fun is => inv_depth h p e is.length is le_rfl

#print axioms spatial_root
#print axioms invSqrt
#print axioms base
#print axioms d
#print axioms const
#print axioms line
#print axioms congr
#print axioms add
#print axioms neg
#print axioms sub
#print axioms smul
#print axioms mul
end JetVariation
end TorusSpace
