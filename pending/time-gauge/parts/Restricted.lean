import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Group
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/- Frames restricted to a subgroup H of all changes of description. H
   holds the frames that respect whatever structure the system is given,
   for example a division into parts. The readings are labels. A law u
   gives one group element for each tick of the dial. -/
namespace Restricted
variable {G : Type*} [Group G] (H : Subgroup G)

/-- Accumulated relation between reading 0 and reading k. -/
def run (u : ℕ → G) : ℕ → G
  | 0 => 1
  | k+1 => u k * run u k

/-- **What can be stopped.** A law can be turned into the law in which
    nothing changes, by frames taken from H at every reading, exactly
    when every tick already lies in H. -/
theorem freezable_iff (u : ℕ → G) :
    (∃ g : ℕ → G, (∀ k, g k ∈ H) ∧ ∀ k, g (k+1) * u k * (g k)⁻¹ = 1) ↔ ∀ k, u k ∈ H := by
  constructor
  · rintro ⟨g, hg, step⟩ k
    have e : u k = (g (k+1))⁻¹ * g k := by
      calc u k = (g (k+1))⁻¹ * (g (k+1) * u k * (g k)⁻¹) * g k := by group
        _ = (g (k+1))⁻¹ * g k := by rw [step k, mul_one]
    rw [e]
    exact H.mul_mem (H.inv_mem (hg (k+1))) (hg k)
  · intro hu
    have mem : ∀ k, run u k ∈ H := by
      intro k
      induction k with
      | zero => exact H.one_mem
      | succ k ih => exact H.mul_mem (hu k) ih
    refine ⟨fun k => (run u k)⁻¹, fun k => H.inv_mem (mem k), fun k => ?_⟩
    show (u k * run u k)⁻¹ * u k * ((run u k)⁻¹)⁻¹ = 1
    group

/-- Any frame changes the accumulated relation by its two end values. -/
theorem accumulated (u u' g : ℕ → G) (step : ∀ k, u' k = g (k+1) * u k * (g k)⁻¹) (n : ℕ) :
    run u' n = g n * run u n * (g 0)⁻¹ := by
  induction n with
  | zero => simp [run]
  | succ n ih => rw [run, run, ih, step n]; group

/-- **What survives.** A quantity that does not change when its argument
    is multiplied by elements of H on either side takes the same value on
    the accumulated relations of any two laws related by frames in H. -/
theorem invariant {α : Type*} (f : G → α) (inv : ∀ a ∈ H, ∀ b ∈ H, ∀ x, f (a * x * b) = f x)
    (u u' g : ℕ → G) (hg : ∀ k, g k ∈ H) (step : ∀ k, u' k = g (k+1) * u k * (g k)⁻¹) (n : ℕ) :
    f (run u' n) = f (run u n) := by
  rw [accumulated u u' g step n]
  exact inv _ (hg n) _ (H.inv_mem (hg 0)) _

/-- Two laws are related by frames in H exactly when one element of H
    carries every accumulated relation of the first into H times the
    corresponding relation of the second. -/
theorem related_iff (u u' : ℕ → G) :
    (∃ g : ℕ → G, (∀ k, g k ∈ H) ∧ ∀ k, u' k = g (k+1) * u k * (g k)⁻¹) ↔
      ∃ h ∈ H, ∀ n, run u' n * h * (run u n)⁻¹ ∈ H := by
  constructor
  · rintro ⟨g, hg, step⟩
    refine ⟨g 0, hg 0, fun n => ?_⟩
    have e : run u' n * g 0 * (run u n)⁻¹ = g n := by
      rw [accumulated u u' g step n]; group
    rw [e]
    exact hg n
  · rintro ⟨h, _, mem⟩
    refine ⟨fun n => run u' n * h * (run u n)⁻¹, mem, fun k => ?_⟩
    show u' k = u' k * run u' k * h * (u k * run u k)⁻¹ * u k * (run u' k * h * (run u k)⁻¹)⁻¹
    group

variable {X : Type*} [MulAction G X]

/-- **Histories.** A history can be made constant by frames in H exactly
    when all its values lie in one orbit of H. -/
theorem still_iff {κ : Type*} (x : κ → X) (k0 : κ) :
    (∃ g : κ → G, (∀ k, g k ∈ H) ∧ ∀ k, g k • x k = x k0) ↔ ∀ k, ∃ h ∈ H, h • x k = x k0 := by
  constructor
  · rintro ⟨g, hg, e⟩ k
    exact ⟨g k, hg k, e k⟩
  · intro h
    choose g hg e using h
    exact ⟨g, hg, e⟩

/-- A quantity constant on the orbits of H is the same in every such
    description, reading by reading. -/
theorem orbit_invariant {κ α : Type*} (f : X → α) (inv : ∀ h ∈ H, ∀ x, f (h • x) = f x)
    (x : κ → X) (g : κ → G) (hg : ∀ k, g k ∈ H) (k : κ) : f (g k • x k) = f (x k) :=
  inv (g k) (hg k) (x k)

#print axioms freezable_iff
#print axioms accumulated
#print axioms invariant
#print axioms related_iff
#print axioms still_iff
#print axioms orbit_invariant
end Restricted

/- Two parts with bases m and n. A frame respects the parts when it is a
   Kronecker product of a matrix on each. -/
namespace Parts
open Matrix
open scoped Kronecker
variable {m n R : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] [CommRing R]

/-- The frames that act on each part separately. -/
def productUnits : Subgroup (Matrix (m × n) (m × n) R)ˣ where
  carrier := {u | ∃ (a : (Matrix m m R)ˣ) (b : (Matrix n n R)ˣ),
    (u : Matrix (m × n) (m × n) R) = (a : Matrix m m R) ⊗ₖ (b : Matrix n n R)}
  one_mem' := ⟨1, 1, by simp⟩
  mul_mem' := by
    rintro u v ⟨a, b, hu⟩ ⟨c, d, hv⟩
    refine ⟨a * c, b * d, ?_⟩
    rw [Units.val_mul, hu, hv, Units.val_mul, Units.val_mul, Matrix.mul_kronecker_mul]
  inv_mem' := by
    rintro u ⟨a, b, hu⟩
    refine ⟨a⁻¹, b⁻¹, ?_⟩
    have left : (u : Matrix (m × n) (m × n) R) *
        ((↑a⁻¹ : Matrix m m R) ⊗ₖ (↑b⁻¹ : Matrix n n R)) = 1 := by
      rw [hu, ← Matrix.mul_kronecker_mul, Units.mul_inv, Units.mul_inv, Matrix.one_kronecker_one]
    exact (Units.inv_eq_of_mul_eq_one_right left)

/-- Controlled flip on two two-level parts. -/
def cnot : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℚ :=
  Matrix.of fun p q => if p.1 = q.1 ∧ p.2 = q.2 + q.1 then 1 else 0

theorem cnot_sq : cnot * cnot = 1 := by
  ext ⟨i, j⟩ ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [cnot, Matrix.mul_apply, Fintype.sum_prod_type]

def cnotUnit : (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℚ)ˣ := ⟨cnot, cnot, cnot_sq, cnot_sq⟩

/-- The controlled flip is not a product of a matrix on each part. -/
theorem cnot_not_product : ¬ ∃ a b : Matrix (Fin 2) (Fin 2) ℚ, cnot = a ⊗ₖ b := by
  rintro ⟨a, b, e⟩
  have e1 := congrFun (congrFun e (0, 0)) (0, 0)
  have e2 := congrFun (congrFun e (1, 0)) (1, 1)
  have e3 := congrFun (congrFun e (0, 0)) (0, 1)
  simp [cnot, Matrix.kroneckerMap_apply] at e1 e2 e3
  rcases e3 with z | z
  · rw [z, zero_mul] at e1; exact one_ne_zero e1
  · rw [z, mul_zero] at e2; exact one_ne_zero e2

/-- **A law that entangles cannot be stopped.** If every tick is the
    controlled flip, no choice of frames that respect the two parts turns
    the law into the one in which nothing changes. -/
theorem cnot_clock :
    ¬ ∃ g : ℕ → (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℚ)ˣ,
        (∀ k, g k ∈ (productUnits : Subgroup (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℚ)ˣ)) ∧
          ∀ k, g (k+1) * cnotUnit * (g k)⁻¹ = 1 := by
  intro h
  obtain ⟨a, b, e⟩ := (Restricted.freezable_iff productUnits (fun _ => cnotUnit)).mp h 0
  exact cnot_not_product ⟨a, b, e⟩

#print axioms cnot_not_product
#print axioms cnot_clock
end Parts

/- Each part in its own picture, when the clock part differentiates.
   g1 and g2 are frames for the two parts. -/
namespace Picture
variable {R : Type*} [Ring R]

/-- **Parts that do not interact can each be stopped.** If each frame
    removes its own part's term and the first part's term commutes with
    the second part's frame, the product frame removes the sum. -/
theorem product_frame (d s1 s2 g1 g2 : R) (h1 : d * g1 - g1 * d = g1 * s1)
    (h2 : d * g2 - g2 * d = g2 * s2) (c : s1 * g2 = g2 * s1) :
    g1 * g2 * (d + (s1 + s2)) = d * (g1 * g2) := by
  have e1 : d * g1 = g1 * d + g1 * s1 := by rw [← h1]; abel
  have e2 : d * g2 = g2 * d + g2 * s2 := by rw [← h2]; abel
  calc g1 * g2 * (d + (s1 + s2))
      = g1 * (g2 * d + g2 * s2) + g1 * (g2 * s1) := by
        simp only [mul_add, mul_assoc]; abel
    _ = g1 * (d * g2) + g1 * (s1 * g2) := by rw [e2, c]
    _ = (g1 * d + g1 * s1) * g2 := by simp only [add_mul, mul_assoc]
    _ = d * (g1 * g2) := by rw [← e1, mul_assoc]

/-- **Only such terms can be stopped.** Whatever a product of two frames
    removes is the sum of what each frame removes on its own. -/
theorem parts_only (d s t1 t2 : R) (g1 g2 : Rˣ) (h1 : d * g1 - g1 * d = g1 * t1)
    (h2 : d * g2 - g2 * d = g2 * t2) (c : t1 * g2 = g2 * t1)
    (still : (g1 : R) * g2 * (d + s) = d * (g1 * g2)) : s = t1 + t2 := by
  have e := product_frame d t1 t2 (g1 : R) (g2 : R) h1 h2 c
  rw [← still, ← Units.val_mul] at e
  have := (Units.mul_right_inj (g1 * g2)).mp e
  exact (add_left_cancel this).symm

#print axioms product_frame
#print axioms parts_only
end Picture
