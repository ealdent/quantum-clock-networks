import DustConvolution

/-! # A spatial-gradient expansion with a nonzero volume branch

The indices of the unknown sequence start one order above the
volume term. Only the integrated kinetic contraction, the spatial
action and the constant metric dilation are used. This file isolates
the recursion and the cyclic cancellation. The ADM specialization
checks all the hypotheses on actual integrated functionals.
-/
noncomputable section
namespace ADM.Gradient
open DustSeries Finset
variable {P X W : Type} [One P] [AddCommGroup W] [Module ℝ W]
set_option maxHeartbeats 700000

structure System (P X W : Type) [One P] [AddCommGroup W] [Module ℝ W] where
  g : P → W →ₗ[ℝ] W →ₗ[ℝ] W
  u : P → W
  v : W
  E : Module.End ℝ W
  D : X → Module.End ℝ W
  symmetry : ∀ N a b, g N a b = g N b a
  cyclic : ∀ N M a b d,
    g N a (g M b d) + g N b (g M d a) + g N d (g M a b) =
    g M a (g N b d) + g M b (g N d a) + g M d (g N a b)
  cross : ∀ N M a, (∀ x, D x a = 0) → g N a (u M) = g M a (u N)
  dilation : ∀ a, g 1 v a = (-1/4 : ℝ) • E a
  weight_g : ∀ N a b, E (g N a b) =
    (-3/2 : ℝ) • g N a b + g N (E a) b + g N a (E b)
  weight_u : ∀ N, E (u N) = (1/2 : ℝ) • u N
  static_g : ∀ x a b, D x a = 0 → D x b = 0 → D x (g 1 a b) = 0
  static_u : ∀ x, D x (u 1) = 0
  static_v : ∀ x, D x v = 0

/-- There is no integral-order resonance in three spatial dimensions. -/
def wt (n : ℕ) := (1/2 : ℝ) - n

theorem wt_ne (n : ℕ) : wt n ≠ 0 := by
  cases n with
  | zero => norm_num [wt]
  | succ n =>
    simp only [wt, Nat.cast_add, Nat.cast_one]
    have h : (0:ℝ) ≤ n := Nat.cast_nonneg _
    linarith

def tripleSum (n : ℕ) (f : ℕ → ℕ → ℕ → W) :=
  ∑ p ∈ antidiagonal n, ∑ q ∈ antidiagonal p.2, f p.1 q.1 q.2

omit [Module ℝ W] in
theorem rotate (n : ℕ) (f : ℕ → ℕ → ℕ → W) :
    tripleSum n f = tripleSum n (fun i j k => f j k i) := by
  rw [tripleSum, tripleSum, DustSeries.triple]
  exact swap_sum n (fun a b => ∑ q ∈ antidiagonal a, f q.1 q.2 b)

theorem rotate_sum (n : ℕ) (f : ℕ → ℕ → ℕ → W) :
    tripleSum n (fun i j k => f i j k + f j k i + f k i j) = (3:ℝ) • tripleSum n f := by
  have h := rotate n f
  have h' := rotate n (fun i j k => f j k i)
  simp only [tripleSum, Finset.sum_add_distrib] at h h' ⊢
  rw [← h', ← h, show (3:ℝ) = 1 + 1 + 1 by norm_num, add_smul, add_smul, one_smul]

namespace System
variable (S : System P X W) (c : ℝ) (N M : P) (p : ℕ → W)

def A : Module.End ℝ W := (2*c) • S.g N S.v

def quad (n : ℕ) : W := ∑ i ∈ antidiagonal n, S.g N (p i.1) (p i.2)

def source : ℕ → W
  | 0 => S.u N
  | n+1 => S.quad N p n

def phase : ℕ → W
  | 0 => (2 / (c * wt 0)) • S.u 1
  | n+1 => (2 / (c * wt (n+1))) •
    ∑ i ∈ antidiagonal n, if _h : i.1 ≤ n ∧ i.2 ≤ n then
      S.g 1 (phase i.1) (phase i.2) else 0
termination_by n => n
decreasing_by all_goals omega

theorem phase_eq (n : ℕ) :
    S.phase c n = (2 / (c * wt n)) • S.source 1 (S.phase c) n := by
  cases n with
  | zero => rw [phase, source]
  | succ n =>
    rw [phase, source, quad]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    have e := mem_antidiagonal.mp hi
    exact dif_pos (by omega)

theorem triple_pair (n : ℕ) :
    (∑ i ∈ antidiagonal n, S.g N (p i.1) (S.quad M p i.2)) =
    (∑ i ∈ antidiagonal n, S.g M (p i.1) (S.quad N p i.2)) := by
  let f (N M : P) (i j k : ℕ) := S.g N (p i) (S.g M (p j) (p k))
  have he : tripleSum n (fun i j k => f N M i j k + f N M j k i + f N M k i j) =
      tripleSum n (fun i j k => f M N i j k + f M N j k i + f M N k i j) := by
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    exact S.cyclic N M _ _ _
  rw [rotate_sum n (f N M), rotate_sum n (f M N)] at he
  simp only [quad, map_sum]
  exact (smul_right_injective W (by norm_num : (3:ℝ) ≠ 0)) he

#print axioms phase_eq
#print axioms wt_ne
#print axioms triple_pair
end System
end ADM.Gradient
