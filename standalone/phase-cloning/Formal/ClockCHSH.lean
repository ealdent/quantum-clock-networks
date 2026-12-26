import Formal.ClockBlocks

/-!
The four product correlations and their stability bound. Any common
classical ensemble of local binary response tables obeys the same
absolute bound of two, regardless of the source of its shared data.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Bell
open Readout

variable {X : Type} [Fintype X]

def chsh (p r s t : ℝ) := p + r + s - t

structure Experiment (X : Type) [Fintype X] where
  A : Bool → Test X
  B : Bool → Test X
  commute : ∀ i j, Together (A i) (B j)

variable (M : Experiment X) (u v : X → ℂ)

def Experiment.obs (i j : Bool) := joint _ _ (M.commute i j)
def corr (i j : Bool) := avg (M.obs i j) u
def score := chsh (corr M u false false) (corr M u false true)
    (corr M u true false) (corr M u true true)

theorem born (i j : Bool) :
    same (M.A i) (M.B j) u - opposite (M.A i) (M.B j) u = corr M u i j :=
  (correlation _ _ (M.commute i j) u).2

theorem continuity (p : weight u = 1) (r : weight v = 1) (c : ℂ) :
    (score M u - score M v)^2 ≤ 64 * weight (u - c • v) := by
  let d (i j : Bool) := corr M u i j - corr M v i j
  have k (i j) : d i j ^ 2 ≤ 4 * weight (u - c • v) := stable (M.obs i j) _ _ p r c
  have t : score M u - score M v =
      (d false false + d false true) + (d true false - d true true) := by
    unfold score chsh d; ring
  rw [t]
  have l (a b : ℝ) : (a+b)^2 ≤ 2*(a^2+b^2) := by nlinarith [sq_nonneg (a-b)]
  refine (l _ _).trans ?_
  nlinarith [k false false,k false true,k true false,k true true,l (d false false) (d false true),
    l (d true false) (-d true true)]

def sign (b : Bool) : ℝ := if b then -1 else 1

omit [Fintype X] in
theorem deterministic (a b c d : Bool) :
    |chsh (sign a * sign c) (sign a * sign d) (sign b * sign c) (sign b * sign d)| = 2 := by
  cases a <;> cases b <;> cases c <;> cases d <;> norm_num [sign,chsh]

def classicalCorr (μ : X → ℝ) (A B : X → Bool) := ∑ x, μ x * (sign (A x) * sign (B x))

theorem classical (μ : X → ℝ) (p : ∀ x, 0 ≤ μ x) (k : ∑ x, μ x = 1)
    (A Z U V : X → Bool) :
    |chsh (classicalCorr μ A U) (classicalCorr μ A V) (classicalCorr μ Z U)
      (classicalCorr μ Z V)| ≤ 2 := by
  simp only [chsh,classicalCorr,← sum_add_distrib,← sum_sub_distrib,
    ← mul_add,← mul_sub]
  refine (abs_sum_le_sum_abs ..).trans ?_
  have t := deterministic
  unfold chsh at t
  refine le_of_eq ?_
  conv_rhs => rw [← one_mul (2:ℝ),← k,sum_mul]
  exact sum_congr rfl fun x _ => by rw [abs_mul,abs_of_nonneg (p _),mul_add,t]

end ClockNetwork.Bell
