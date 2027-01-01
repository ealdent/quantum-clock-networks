import DustConvolution
import DustCurve

/-! # Coefficientwise solution of a linear evolution equation

Formal derivatives are in the radial parameter. Genuine directional
derivatives of each coefficient are checked alongside them.
-/

noncomputable section
namespace ADM.DustSeries
open Finset
variable {U : Type} [AddCommGroup U] [Module ℝ U]
variable (A : ℕ → Module.End ℝ U) (p₀ : U) (g : ℕ → U)

def evolve : ℕ → U
  | 0 => p₀
  | n+1 => ((n:ℝ)+1)⁻¹ • (g n + ∑ p ∈ antidiagonal n,
      if _h : p.2 ≤ n then A p.1 (evolve p.2) else 0)
termination_by n => n
decreasing_by omega

@[simp] theorem evolve_zero : evolve A p₀ g 0 = p₀ := by rw [evolve]

theorem evolve_succ (n : ℕ) :
    evolve A p₀ g (n+1) = ((n:ℝ)+1)⁻¹ • (g n + act A (evolve A p₀ g) n) := by
  rw [evolve]
  congr 2
  apply sum_congr rfl
  intro p hp
  have h := mem_antidiagonal.mp hp
  exact dif_pos (by omega)

theorem evolve_deriv : deriv (evolve A p₀ g) = g + act A (evolve A p₀ g) := by
  funext n
  rw [deriv, evolve_succ, smul_inv_smul₀ (by positivity), Pi.add_apply]


theorem act_restrict {p q : ℕ → U} {n : ℕ} (h : ∀ m ≤ n, p m = q m) :
    act A p n = act A q n := by
  apply sum_congr rfl
  intro i hi
  have e := mem_antidiagonal.mp hi
  rw [h i.2 (by omega)]

theorem evolve_unique {p : ℕ → U} (h : p 0 = p₀) (hp : deriv p = g + act A p) :
    p = evolve A p₀ g := by
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rw [evolve_zero, h]
    | succ n =>
      have e := congrFun hp n
      rw [deriv, Pi.add_apply, act_restrict A
        (fun m l => ih m (Nat.lt_succ_of_le l))] at e
      rw [evolve_succ, ← e, inv_smul_smul₀ (by positivity)]

def radial : ℕ → U := evolve A p₀ 0

def response (C : ℕ → Module.End ℝ U) : ℕ → U :=
  evolve A 0 (act C (radial A p₀))

@[simp] theorem radial_zero : radial A p₀ 0 = p₀ := evolve_zero _ _ _

theorem radial_deriv : deriv (radial A p₀) = act A (radial A p₀) := by
  rw [radial, evolve_deriv, zero_add]

theorem radial_succ (n : ℕ) :
    radial A p₀ (n+1) = ((n:ℝ)+1)⁻¹ • act A (radial A p₀) n := by
  rw [radial, evolve_succ, Pi.zero_apply, zero_add]

variable (C : ℕ → Module.End ℝ U)

@[simp] theorem response_zero : response A p₀ C 0 = 0 := evolve_zero _ _ _

theorem response_deriv :
    deriv (response A p₀ C) = act C (radial A p₀) + act A (response A p₀ C) :=
  evolve_deriv _ _ _

theorem response_succ (n : ℕ) :
    response A p₀ C (n+1) =
      ((n:ℝ)+1)⁻¹ • (act C (radial A p₀) n + act A (response A p₀ C) n) :=
  evolve_succ _ _ _ _

theorem radial_curve (B : ℝ → ℕ → Module.End ℝ U)
    (hb : B 0 = A) (h : ∀ n, Curve (fun t => B t n) (C n)) (n : ℕ) :
    Curve (fun t => radial (B t) p₀ n) (response A p₀ C n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp only [radial_zero, response_zero]; exact Curve.const _
    | succ n =>
      simp_rw [radial_succ, response_succ]
      have h' (i : ℕ × ℕ) (hi : i ∈ antidiagonal n) :
          Curve (fun t => B t i.1 (radial (B t) p₀ i.2))
            (C i.1 (radial A p₀ i.2) + A i.1 (response A p₀ C i.2)) := by
        have he := mem_antidiagonal.mp hi
        have hi' := (h i.1).bilin (ih i.2 (by omega))
          (LinearMap.id : Module.End ℝ U →ₗ[ℝ] U →ₗ[ℝ] U)
        rw [hb] at hi'
        exact hi'
      simp only [act, ← sum_add_distrib]
      exact (Curve.sum _ h').smul _


theorem transport (X : Module.End ℝ U) (h₀ : X p₀ = 0)
    (hx : ∀ i u, X (A i u) = A i (X u) - C i u) (n : ℕ) :
    X (radial A p₀ n) = -response A p₀ C n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rw [radial_zero, response_zero, h₀, neg_zero]
    | succ n =>
      rw [radial_succ, response_succ, map_smul, ← smul_neg]
      simp only [act, map_sum, ← sum_add_distrib, ← sum_neg_distrib]
      congr 1
      apply sum_congr rfl
      intro i hi
      have he := mem_antidiagonal.mp hi
      rw [hx, ih i.2 (by omega), map_neg]
      abel

#print axioms evolve_unique
#print axioms radial_deriv
#print axioms radial_curve
#print axioms transport
end ADM.DustSeries
