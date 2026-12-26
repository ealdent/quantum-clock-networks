import Mathlib.Analysis.Matrix
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Coherent nearest-neighbour hopping with a drain only at the far end.
In the phase convention ψ_j = (-i)^j a_j, the surviving amplitudes evolve
under a real skew matrix minus a single diagonal entry. Time is a parameter
of this autonomous dynamical model, not a control input to a gate.
-/
noncomputable section
namespace ClockNetwork.LocalAbsorb
open Matrix Finset Filter
open scoped Matrix.Norms.Operator Topology

abbrev Site (n : ℕ) := Fin (n + 1)
abbrev Mat (n : ℕ) := Matrix (Site n) (Site n) ℝ

def shift (n : ℕ) : Mat n := Matrix.of fun i j => if i.val = j.val + 1 then 1 else 0

def pin {n : ℕ} (k : Site n) : Mat n :=
  Matrix.of fun i j => if i = k ∧ j = k then 1 else 0

def generator (n : ℕ) : Mat n := shift n - (shift n)ᵀ - pin (Fin.last n)
def dual (n : ℕ) : Mat n := shift n - (shift n)ᵀ - pin 0
def factor (n : ℕ) : Mat n := 1 + (shift n)ᵀ
def flow (n : ℕ) (t : ℝ) : Mat n := NormedSpace.exp ℝ (t • generator n)
def survival (n : ℕ) (t : ℝ) := ∑ i, (flow n t i 0)^2
def budget (n : ℕ) (t : ℝ) := ∑ i, ∑ j, ((flow n t * factor n) i j)^2

variable (n : ℕ)

theorem shift_start : shift n * (shift n)ᵀ = 1 - pin 0 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  induction i using Fin.cases with
  | zero => simp [shift, one_apply, pin, eq_comm]
  | succ i =>
    simp only [shift, of_apply, transpose_apply, ite_mul, one_mul, zero_mul]
    simp [one_apply, pin, ← Fin.ext_iff, ne_of_lt i.isLt]
    simp [Fin.ext_iff, eq_comm]

theorem shift_finish : (shift n)ᵀ * shift n = 1 - pin (Fin.last n) := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  induction i using Fin.lastCases with
  | last =>
    have h (x : Fin n) : x.val ≠ n := ne_of_lt x.isLt
    simp [shift, one_apply, pin, eq_comm, fun x => (h x).symm]
  | cast i =>
    simp only [shift, of_apply, transpose_apply, ite_mul, one_mul, zero_mul]
    simp [one_apply, pin, ← Fin.ext_iff]
    simp [Fin.ext_iff]

theorem intertwine : generator n * factor n = factor n * dual n := by
  have h₁ : pin (Fin.last n) * (shift n)ᵀ = 0 := by
    ext i j
    simp only [Matrix.mul_apply, pin, of_apply, ite_mul, one_mul, zero_mul]
    by_cases e : i = Fin.last n <;> simp [e, shift, ne_of_lt j.isLt]
  have h₂ : (shift n)ᵀ * pin (0 : Site n) = 0 := by
    ext i j
    simp [Matrix.mul_apply, pin, shift, mul_ite, ite_and]
  unfold generator factor dual
  rw [mul_add, add_mul, mul_one, one_mul, sub_mul, sub_mul, mul_sub, mul_sub,
    shift_start, shift_finish, h₁, h₂]
  abel

theorem skew_loss (K : Mat n) (k : Site n)
    (h : ∀ i j, K i j + K j i = if i = k ∧ j = k then -2 else 0)
    (v : Site n → ℝ) :
    ∑ i, 2 * v i * (∑ j, K i j * v j) = -2 * (v k)^2 := by
  simp only [Finset.mul_sum]
  have hswap : (∑ i, ∑ j, v i * (K j i * v j)) = ∑ i, ∑ j, v i * (K i j * v j) := by
    rw [Finset.sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  calc
    _ = (∑ i, ∑ j, v i * (K i j * v j)) + ∑ i, ∑ j, v i * (K j i * v j) := by
      rw [hswap, ← Finset.sum_add_distrib]
      apply sum_congr rfl
      intro i _
      rw [← Finset.sum_add_distrib]
      exact sum_congr rfl fun _ _ => by ring
    _ = ∑ i, ∑ j, (K i j + K j i) * v i * v j := by
      simp only [← Finset.sum_add_distrib]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    _ = _ := by
      simp [h, ite_and, ite_mul]
      ring

theorem generator_skew (i j : Site n) :
    generator n i j + generator n j i =
    if i = Fin.last n ∧ j = Fin.last n then -2 else 0 := by
  simp only [generator, sub_apply, transpose_apply, pin, of_apply, and_comm (a := j = Fin.last n)]
  split <;> ring

theorem dual_skew (i j : Site n) :
    (dual n)ᵀ i j + (dual n)ᵀ j i =
    if i = 0 ∧ j = 0 then -2 else 0 := by
  simp only [dual, sub_apply, transpose_apply, pin, of_apply, and_comm (a := j = 0)]
  split <;> ring

theorem budget_initial : budget n 0 = 2 * (n:ℝ) + 1 := by
  have h : factor n * (factor n)ᵀ = 1 + shift n + (shift n)ᵀ + (1 - pin (Fin.last n)) := by
    unfold factor
    rw [transpose_add, transpose_transpose, transpose_one, add_mul, one_mul, mul_add,
      mul_one, shift_finish]
    abel
  have row (i : Site n) : (∑ j, (factor n i j)^2) = 2 - if i = Fin.last n then 1 else 0 := by
    have e := congrArg (fun x : Mat n => x i i) h
    simpa [Matrix.mul_apply, pow_two, shift, pin, one_apply, show (2:ℝ) = 1+1 by norm_num,
      sub_eq_add_neg, add_assoc] using e
  simp [budget, flow, NormedSpace.exp_zero, row, Finset.sum_sub_distrib]
  ring

theorem survival_initial : survival n 0 = 1 := by
  simp [survival, flow, NormedSpace.exp_zero, one_apply]

theorem budget_nonneg (t : ℝ) : 0 ≤ budget n t :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem survival_nonneg (t : ℝ) : 0 ≤ survival n t :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem entry_deriv {f : ℝ → Mat n} {d : Mat n} {t : ℝ}
    (hf : HasDerivAt f d t) (i j : Site n) :
    HasDerivAt (fun u => f u i j) (d i j) t := by
  exact (LinearMap.toContinuousLinearMap (entryLinearMap ℝ ℝ i j)).hasFDerivAt.comp_hasDerivAt t hf

theorem loss (t : ℝ) :
    HasDerivAt (survival n) (-2 * (flow n t (Fin.last n) 0)^2) t := by
  have h : HasDerivAt (flow n) (generator n * flow n t) t :=
    hasDerivAt_exp_smul_const' _ _
  rw [← skew_loss n _ _ (generator_skew n) (fun i => flow n t i 0)]
  apply HasDerivAt.fun_sum
  intro i _
  simpa [Matrix.mul_apply] using (entry_deriv n h i 0).fun_pow 2

theorem right_flow (t : ℝ) :
    HasDerivAt (fun u => flow n u * factor n) (flow n t * factor n * dual n) t := by
  have h : HasDerivAt (flow n) (flow n t * generator n) t :=
    hasDerivAt_exp_smul_const _ _
  have g := h.mul_const (factor n)
  rw [Matrix.mul_assoc, intertwine, ← Matrix.mul_assoc] at g
  exact g

theorem row_loss (i : Site n) (t : ℝ) :
    HasDerivAt (fun u => ∑ j, ((flow n u * factor n) i j)^2)
      (-2 * (flow n t i 0)^2) t := by
  have hc : (flow n t * factor n) i 0 = flow n t i 0 := by
    simp [factor, one_apply, Matrix.mul_apply, shift]
  rw [← hc, ← skew_loss n _ _ (dual_skew n) (fun j => (flow n t * factor n) i j)]
  apply HasDerivAt.fun_sum
  intro j _
  simpa only [transpose_apply, Matrix.mul_apply, mul_comm, Nat.cast_ofNat, Nat.reduceSub,
    pow_one] using (entry_deriv n (right_flow n t) i j).fun_pow 2

theorem spent (t : ℝ) : HasDerivAt (budget n) (-2 * survival n t) t := by
  rw [survival, Finset.mul_sum]
  exact HasDerivAt.fun_sum (fun i _ => row_loss n i t)

theorem survival_antitone : Antitone (survival n) :=
  antitone_of_hasDerivAt_nonpos (loss n) fun _ =>
    mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)

/-- The extra term eliminates the integral from the tail estimate. -/
theorem timed_budget {t : ℝ} (ht : 0 ≤ t) :
    budget n t + 2*t * survival n t ≤ 2 * (n:ℝ) + 1 := by
  have h (s : ℝ) : HasDerivAt (fun u => budget n u + 2*u * survival n u)
        (-4*s * (flow n s (Fin.last n) 0)^2) s := by
    convert (spent n s).add (((hasDerivAt_id' s).const_mul (2:ℝ)).mul (loss n s)) using 1
    ring
  have ha : AntitoneOn (fun u => budget n u + 2*u * survival n u) (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
    · exact fun x _ => (h x).continuousAt.continuousWithinAt
    · exact fun x _ => (h x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(h x).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (interior_subset hx)) (sq_nonneg _)
  simpa [budget_initial] using ha (Set.left_mem_Ici (a := (0:ℝ))) ht ht

theorem tail {t : ℝ} (ht : 0 < t) :
    survival n t ≤ (2 * (n:ℝ) + 1)/(2*t) := by
  rw [le_div_iff₀ (by positivity)]
  linarith [timed_budget n ht.le, budget_nonneg n t]

theorem drains : Tendsto (survival n) atTop (𝓝 0) := by
  have e : Tendsto (fun t : ℝ => (2 * (n:ℝ) + 1)/(2*t)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (by norm_num))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds e
    (Eventually.of_forall (survival_nonneg n))
    ((eventually_gt_atTop (0:ℝ)).mono fun _ ht => tail n ht)

/-- Commutation with its own generator recovers each column of the
evolution from earlier ones. This rules out a residual dark subspace. -/
theorem forward (t : ℝ) (i : Site n) (j : Fin n) :
    flow n t i j.succ =
      (∑ k, generator n i k * flow n t k j.castSucc) +
      ∑ k : Site n, if j.val = k.val+1 then flow n t i k else 0 := by
  have a : HasDerivAt (flow n) (generator n * flow n t) t := hasDerivAt_exp_smul_const' _ _
  have b : HasDerivAt (flow n) (flow n t * generator n) t := hasDerivAt_exp_smul_const _ _
  have d : (generator n * flow n t) i j.castSucc = (flow n t * generator n) i j.castSucc :=
    congrArg (fun x : Mat n => x i j.castSucc) (a.unique b)
  have h (k : Site n) : flow n t i k * generator n k j.castSucc =
       (if k = j.succ then flow n t i k else 0) -
       if j.val = k.val+1 then flow n t i k else 0 := by
    have he : k.val = j.val+1 ↔ k = j.succ := by simp [Fin.ext_iff]
    simp [generator, pin, shift, he, mul_sub, mul_ite]
  simp only [Matrix.mul_apply, h, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, if_true] at d
  linarith

private theorem sum_zero_limit {α : Type} [Fintype α] {f : ℝ → α → ℝ}
    (h : ∀ j, Tendsto (fun t => f t j) atTop (𝓝 0)) :
    Tendsto (fun t => ∑ j, f t j) atTop (𝓝 0) := by
  simpa using (tendsto_finset_sum Finset.univ (fun j _ => h j))

theorem columns (j i : Site n) : Tendsto (fun t => flow n t i j) atTop (𝓝 0) := by
  induction j using WellFoundedLT.induction generalizing i with
  | ind j ih =>
    induction j using Fin.cases with
    | zero =>
      apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
      have h : Tendsto (fun t => (flow n t i 0)^2) atTop (𝓝 0) :=
        squeeze_zero (fun _ => sq_nonneg _) (fun t => Finset.single_le_sum
          (f := fun k => (flow n t k 0)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)) (drains n)
      simpa only [Real.sqrt_zero, Real.sqrt_sq_eq_abs] using h.sqrt
    | succ j =>
      simp_rw [forward n]
      rw [show 𝓝 (0:ℝ) = 𝓝 ((0:ℝ)+0) by simp]
      apply Tendsto.add
      · apply sum_zero_limit
        intro k
        simpa using (ih j.castSucc (Fin.castSucc_lt_succ j) k).const_mul (generator n i k)
      · apply sum_zero_limit
        intro k
        by_cases e : j.val = k.val + 1
        · simp only [if_pos e]
          exact ih k (by change k.val < j.val + 1; omega) i
        · simp only [if_neg e]
          exact tendsto_const_nhds

theorem budget_vanish : Tendsto (budget n) atTop (𝓝 0) := by
  unfold budget
  apply sum_zero_limit
  intro i
  apply sum_zero_limit
  intro j
  have h : Tendsto (fun t => (flow n t * factor n) i j) atTop (𝓝 0) := by
    simp only [Matrix.mul_apply]
    apply sum_zero_limit
    intro k
    simpa using (columns n k i).mul_const (factor n k j)
  simpa using h.pow 2

/-- The mean waiting time, expressed as the integral of survival. -/
theorem mean : Tendsto (fun t : ℝ => ∫ u in (0:ℝ)..t, survival n u) atTop
    (𝓝 ((2*(n:ℝ)+1)/2)) := by
  have h (s : ℝ) : HasDerivAt (fun t => -(budget n t)/2) (survival n s) s := by
    convert (spent n s).neg.div_const (2:ℝ) using 1
    ring
  have hc : Continuous (survival n) := continuous_iff_continuousAt.mpr fun t =>
    (loss n t).continuousAt
  have e (t : ℝ) : (∫ u in (0:ℝ)..t, survival n u) = -(budget n t)/2 - (-(budget n 0)/2) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => h s) (hc.intervalIntegrable _ _)
  simp_rw [e, budget_initial]
  simpa only [neg_zero, zero_div, zero_sub, neg_div, neg_neg] using
    ((budget_vanish n).neg.div_const (2:ℝ)).sub_const (-(2*(n:ℝ)+1)/2)

end ClockNetwork.LocalAbsorb
