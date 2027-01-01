import DustConvolution
import Mathlib.Analysis.Complex.Basic

/-! # Linear equations for formal coefficients of waves

Only the coefficient order is graded. The endomorphisms can be
noncommutative. Two orderings of the convolution are interchanged
only under an explicit cross-commutation hypothesis.
-/
noncomputable section
namespace ADM.HJExp
open Finset
variable {W : Type} [AddCommGroup W] [Module ℂ W]

def br (A B : Module.End ℂ W) := A * B - B * A

theorem br_apply (A B : Module.End ℂ W) (w : W) : br A B w = A (B w) - B (A w) := rfl

def act (A : ℕ → Module.End ℂ W) (p : ℕ → W) (n : ℕ) : W :=
  ∑ i ∈ antidiagonal n, A i.1 (p i.2)

def deriv (p : ℕ → W) (n : ℕ) : W := ((n:ℂ)+1) • p (n+1)

theorem degree_ne (n : ℕ) : (n:ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n

theorem deriv_act (A : ℕ → Module.End ℂ W) (p : ℕ → W) (n : ℕ) :
    deriv (act A p) n = act (deriv A) p n + act A (deriv p) n := by
  let f (i : ℕ × ℕ) := (i.1:ℂ) • A i.1 (p i.2)
  let g (i : ℕ × ℕ) := (i.2:ℂ) • A i.1 (p i.2)
  have e : deriv (act A p) n = ∑ i ∈ antidiagonal (n+1), (f i + g i) := by
    rw [deriv, act, Finset.smul_sum]
    apply sum_congr rfl
    intro i hi
    have h := congrArg (Nat.cast : ℕ → ℂ) (mem_antidiagonal.mp hi)
    simp only [Nat.cast_add, Nat.cast_one] at h
    rw [← h, add_smul]
  rw [e, sum_add_distrib, Finset.Nat.sum_antidiagonal_succ (f := f),
    Finset.Nat.sum_antidiagonal_succ' (f := g)]
  simp only [f, g, act, deriv, Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_smul,
    zero_add, map_smul, LinearMap.smul_apply]

theorem commute_act (A B : ℕ → Module.End ℂ W)
    (h : ∀ i j, A i * B j = B j * A i) (p : ℕ → W) (n : ℕ) :
    act A (act B p) n = act B (act A p) n := by
  simp only [act, map_sum]
  rw [DustSeries.triple n (fun i j k => A i (B j (p k))),
      DustSeries.triple n (fun i j k => B i (A j (p k)))]
  apply sum_congr rfl
  intro t _
  rw [DustSeries.swap_sum t.1 (fun i j => B i (A j (p t.2)))]
  exact sum_congr rfl fun i _ => LinearMap.congr_fun (h i.1 i.2) _

/-- Formal initial value problem with a complex-linear generator. -/
def evolve (A : ℕ → Module.End ℂ W) (seed : W) : ℕ → W
  | 0 => seed
  | n+1 => ((n:ℂ)+1)⁻¹ • (∑ i ∈ antidiagonal n,
      if _h : i.2 ≤ n then A i.1 (evolve A seed i.2) else 0)
termination_by n => n
decreasing_by omega

theorem evolve_zero (A : ℕ → Module.End ℂ W) (seed : W) : evolve A seed 0 = seed := by
  rw [evolve]

theorem evolve_deriv (A : ℕ → Module.End ℂ W) (seed : W) :
    deriv (evolve A seed) = act A (evolve A seed) := by
  funext n
  rw [deriv, evolve, smul_inv_smul₀ (degree_ne n), act]
  apply sum_congr rfl
  intro i hi
  have e := mem_antidiagonal.mp hi
  exact dif_pos (by omega)

theorem commute_deriv (A : ℕ → Module.End ℂ W) (p : ℕ → W)
    (hp : deriv p = act A p) (D : Module.End ℂ W) (n : ℕ) :
    deriv (D ∘ p) n =
      act (fun i => br D (A i)) p n + act A (D ∘ p) n := by
  have eq : deriv (D ∘ p) n = D (deriv p n) := by
    rw [deriv, deriv, map_smul]
    rfl
  rw [eq, hp]
  simp only [act, br_apply, Function.comp_apply, map_sum, sum_sub_distrib, sub_add_cancel]

/-- If the differentiated commutator coincides on p with B' and all
coefficients of B commute with those of A, then D p and B p solve the
same inhomogeneous equation with the same initial condition. -/
theorem transfer (A B : ℕ → Module.End ℂ W) (p : ℕ → W)
    (hp : deriv p = act A p) (D : Module.End ℂ W)
    (h0 : D (p 0) = B 0 (p 0)) (hc : ∀ i j, B i * A j = A j * B i)
    (hf : ∀ n, act (fun i => br D (A i)) p n = act (deriv B) p n) :
    ∀ n, D (p n) = act B p n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simpa only [act, Nat.antidiagonal_zero, sum_singleton] using h0
    | succ n =>
      have e : act A (D ∘ p) n = act A (act B p) n := by
        apply sum_congr rfl
        intro i hi
        have a := mem_antidiagonal.mp hi
        exact congrArg (A i.1) (ih i.2 (by omega))
      have r : deriv (D ∘ p) n = deriv (act B p) n := by
        rw [commute_deriv A p hp, hf, e, deriv_act, hp, commute_act B A hc]
      exact smul_right_injective W (degree_ne n) r

#print axioms deriv_act
#print axioms commute_act
#print axioms evolve_deriv
#print axioms transfer
end ADM.HJExp
