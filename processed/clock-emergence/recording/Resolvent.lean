import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
Sharp supporting line for a graph with constant diagonal resolvent.
The hypotheses are the weak equations of (L + s I) r_m = δ_m,
positive weights, and equal diagonal entries. Spectral and geometric
consequences are in the manuscript.
-/
noncomputable section
open Finset
namespace GraphResolvent
variable {V E : Type} [Fintype V] [Fintype E]

structure Problem (V E : Type) where
  x : E → V
  y : E → V
  w : E → ℝ
  s : ℝ
  weights : ∀ e, 0 ≤ w e
  shift : 0 < s

variable (G : Problem V E)

def form (f g : V → ℝ) : ℝ :=
  (∑ e, G.w e * ((f (G.x e) - f (G.y e)) * (g (G.x e) - g (G.y e)))) +
    G.s * ∑ i, f i * g i

theorem positive (f : V → ℝ) : 0 ≤ form G f f :=
  add_nonneg (sum_nonneg (fun e _ => mul_nonneg (G.weights e) (mul_self_nonneg _)))
    (mul_nonneg G.shift.le (sum_nonneg fun _ _ => mul_self_nonneg _))

theorem expand (f h : V → ℝ) (a b : ℝ) :
    let z := fun x => a * f x - b * h x
    form G z z = a ^ 2 * form G f f - 2 * a * b * form G h f + b ^ 2 * form G h h := by
  dsimp only [form]
  have edge :
      ∑ e, G.w e * ((a * f (G.x e) - b * h (G.x e) - (a * f (G.y e) - b * h (G.y e))) *
        (a * f (G.x e) - b * h (G.x e) - (a * f (G.y e) - b * h (G.y e)))) =
      a ^ 2 * ∑ e, G.w e * ((f (G.x e) - f (G.y e)) * (f (G.x e) - f (G.y e))) -
      2 * a * b * ∑ e, G.w e * ((h (G.x e) - h (G.y e)) * (f (G.x e) - f (G.y e))) +
      b ^ 2 * ∑ e, G.w e * ((h (G.x e) - h (G.y e)) * (h (G.x e) - h (G.y e))) := by
    rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun e _ => by ring
  have site :
      ∑ i, (a * f i - b * h i) * (a * f i - b * h i) =
      a ^ 2 * ∑ i, f i * f i - 2 * a * b * ∑ i, h i * f i + b ^ 2 * ∑ i, h i * h i := by
    rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [edge,site]
  ring

theorem slack (m : V) (h : V → ℝ) (res : ∀ f, form G h f = f m)
    (ha : 0 < h m) (f : V → ℝ) :
    let z := fun i => f i - f m / h m * h i
    form G z z = form G f f - f m ^ 2 / h m ∧
    G.s * (∑ i, (z i) ^ 2) ≤ form G f f - f m ^ 2 / h m := by
  intro z
  have e : form G z z = form G f f - f m ^ 2 / h m := by
    have t := expand G f h 1 (f m / h m)
    simp only [one_mul, res f, res h] at t
    dsimp [z]
    rw [t]
    field_simp
    ring
  refine ⟨e, ?_⟩
  rw [← e, form]
  simp only [pow_two]
  exact le_add_of_nonneg_left (sum_nonneg (fun i _ =>
    mul_nonneg (G.weights i) (mul_self_nonneg _)))

theorem gap (m : V) (h : V → ℝ) (res : ∀ f, form G h f = f m)
    (ha : 0 < h m) (f : V → ℝ) (orthogonal : ∑ i, f i * h i = 0) :
    G.s * (∑ i, f i ^ 2) ≤ form G f f - f m ^ 2 / h m := by
  let c := f m / h m
  have e : ∑ i, (f i - c * h i) ^ 2 =
      ∑ i, f i ^ 2 - (2*c) * ∑ i, f i*h i + c^2 * ∑ i, h i ^ 2 := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl (fun i _ => by ring)
  rw [orthogonal, mul_zero, sub_zero] at e
  apply le_trans _ (slack G m h res ha f).2
  apply mul_le_mul_of_nonneg_left _ G.shift.le
  rw [e]
  exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _)
    (sum_nonneg fun _ _ => sq_nonneg _))

theorem simulation {M : Type} [Fintype M] (q loss dist : M → ℝ) (budget : ℝ)
    (hq : ∑ m, q m = 1) (weights : ∀ m, 0 ≤ q m)
    (he : ∑ m, q m * loss m ≤ budget)
    (hd : ∀ m, dist m ^ 2 ≤ loss m) :
    (∑ m, q m * dist m) ^ 2 ≤ budget := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun m => Real.sqrt (q m))
    (fun m => Real.sqrt (q m) * dist m)
  simp only [← mul_assoc, ← pow_two, mul_pow, Real.sq_sqrt (weights _), hq, one_mul] at h
  apply le_trans h
  apply le_trans _ he
  exact sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (hd m) (weights m)

theorem column (m : V) (h : V → ℝ) (res : ∀ f, form G h f = f m)
    (ha : 0 < h m) (f : V → ℝ) : f m ^ 2 ≤ h m * form G f f := by
  have s := (slack G m h res ha f).1
  have le := sub_nonneg.mp (s ▸ positive G (fun i => f i - f m / h m * h i) :
    0 ≤ form G f f - f m ^ 2 / h m)
  rw [mul_comm]
  exact (div_le_iff₀ ha).mp le

theorem support (r : V → V → ℝ) (a : ℝ) (ha : 0 < a)
    (res : ∀ m f, form G (r m) f = f m) (diag : ∀ m, r m m = a) (v : V → V → ℝ) :
    ∑ m, (v m m) ^ 2 ≤ a * ∑ m, form G (v m) (v m) := by
  rw [mul_sum]
  apply sum_le_sum
  intro m _
  rw [← diag m]
  exact column G m (r m) (res m) (diag m ▸ ha) (v m)

theorem tight (r : V → V → ℝ) (a : ℝ)
    (res : ∀ m f, form G (r m) f = f m) (diag : ∀ m, r m m = a) (c : V → ℝ) :
    let v := fun m i => c m * r m i
    ∑ m, (v m m) ^ 2 = a * ∑ m, form G (v m) (v m) := by
  dsimp only
  rw [mul_sum]
  apply sum_congr rfl
  intro m _
  have e := expand G (r m) (r m) (c m) 0
  simp only [zero_mul, sub_zero, mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow] at e
  rw [e, res m, diag m]
  ring

end GraphResolvent

#print axioms GraphResolvent.slack
#print axioms GraphResolvent.gap
#print axioms GraphResolvent.simulation
#print axioms GraphResolvent.column
#print axioms GraphResolvent.support
#print axioms GraphResolvent.tight
