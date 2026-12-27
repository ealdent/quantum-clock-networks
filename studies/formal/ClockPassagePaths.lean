import Formal.ClockPassageBasis
import Mathlib.Algebra.BigOperators.Option
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith

/-!
Independent loss of coherence at a four-label interface.
For a fixed final detector mode, f assigns an amplitude to each path.
Settings, intermediate unitaries, and retained outcome registers may
all be included in f. A pass is a sum of squared amplitudes of orthogonal
final modes. No conditional normalization of selected runs is allowed.
-/
noncomputable section
namespace ClockNetwork.Passage
open Complex (normSq)
open Finset

/-- The hidden system has a blank and four mutually orthogonal labels. -/
def tag (p : ℝ) (j : Label) : Option Label → ℂ
  | none => Real.sqrt (1-p)
  | some i => if i = j then Real.sqrt p else 0

theorem tag_unit {p : ℝ} (h : 0 ≤ p) (u : p ≤ 1) (j : Label) :
    ∑ k, normSq (tag p j k) = 1 := by
  rw [Fintype.sum_option]
  simp [tag, Complex.normSq_ofReal, apply_ite normSq,
    Real.mul_self_sqrt h, Real.mul_self_sqrt (sub_nonneg.mpr u)]

/-- One environmental output component after a coherent continuation. -/
def branch (p : ℝ) (f : Label → ℂ) (k : Option Label) := ∑ j, tag p j k * f j

theorem blank (p : ℝ) (f : Label → ℂ) :
    branch p f none = (Real.sqrt (1-p) : ℂ) * ∑ j, f j := by
  simp [branch, tag, mul_sum]

theorem labelled (p : ℝ) (f : Label → ℂ) (i : Label) :
    branch p f (some i) = (Real.sqrt p : ℂ) * f i := by
  simp [branch, tag, ite_mul]

/-- A reversible hidden copy with a blank component is observationally
identical to an incoherent choice to dephase. The amplitudes f are arbitrary. -/
theorem hidden_copy {p : ℝ} (h : 0 ≤ p) (u : p ≤ 1) (f : Label → ℂ) :
    ∑ k, normSq (branch p f k) =
      (1-p) * normSq (∑ j, f j) + p * ∑ j, normSq (f j) := by
  rw [Fintype.sum_option, blank]
  simp only [labelled, map_mul, Complex.normSq_ofReal, Real.mul_self_sqrt h,
    Real.mul_self_sqrt (sub_nonneg.mpr u), ← mul_sum]

private theorem four_real (a b c d : ℝ) :
    (a+b+c+d)^2 ≤ 4 * (a*a+b*b+c*c+d*d) := by
  nlinarith [sq_nonneg (a-b), sq_nonneg (a-c), sq_nonneg (a-d),
    sq_nonneg (b-c), sq_nonneg (b-d), sq_nonneg (c-d)]

theorem four_paths (f : Label → ℂ) :
    normSq (∑ j, f j) ≤ 4 * ∑ j, normSq (f j) := by
  simp only [Fin.sum_univ_four, Complex.normSq_apply, Complex.add_re, Complex.add_im]
  linarith [four_real (f 0).re (f 1).re (f 2).re (f 3).re,
    four_real (f 0).im (f 1).im (f 2).im (f 3).im]

/-- Weight that even a perfect record leaves indistinguishable from no loss. -/
def survival (p : ℝ) := 1 - 3*p/4

theorem survival_nonneg {p : ℝ} (u : p ≤ 1) : 0 ≤ survival p := by
  unfold survival
  linarith

abbrev Paths := List Label → ℂ

/-- Sum over all coherent label paths of the specified length. -/
def together : ℕ → Paths → ℂ
  | 0, f => f []
  | n+1, f => ∑ j, together n (fun r => f (j::r))

/-- At each interface, merge amplitudes with probability 1-p and
merge only probabilities with probability p. No restriction to product f. -/
def weight (p : ℝ) : ℕ → Paths → ℝ
  | 0, f => normSq (f [])
  | n+1, f => (1-p) * weight p n (fun r => ∑ j, f (j::r)) +
    p * ∑ j, weight p n (fun r => f (j::r))

theorem together_sum (n : ℕ) (g : Label → Paths) :
    together n (fun r => ∑ j, g j r) = ∑ j, together n (g j) := by
  induction n generalizing g with
  | zero => simp [together]
  | succ n ih =>
    simp only [together]
    rw [sum_comm (f := fun j k => together n (fun r => g j (k::r)))]
    exact sum_congr rfl fun k _ => ih (fun j r => g j (k::r))

theorem coherent (n : ℕ) (f : Paths) :
    weight 0 n f = normSq (together n f) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [weight, sub_zero, one_mul, zero_mul, add_zero, ih]
    rw [together_sum n (fun j r => f (j::r))]
    rfl

theorem unavoidable {p : ℝ} (h : 0 ≤ p) (u : p ≤ 1) (n : ℕ) (f : Paths) :
    survival p ^ n * normSq (together n f) ≤ weight p n f := by
  induction n generalizing f with
  | zero => simp [weight, together]
  | succ n ih =>
    rw [weight, pow_succ, together]
    let g : Label → Paths := fun j r => f (j::r)
    have h₁ := ih (fun r => ∑ j, g j r)
    rw [together_sum n g] at h₁
    have h₂ := sum_le_sum (s := univ) (fun j _ => ih (g j))
    rw [← mul_sum] at h₂
    have h₃ := mul_le_mul_of_nonneg_left (four_paths (fun j => together n (g j)))
      (show 0 ≤ p * survival p ^ n from mul_nonneg h (pow_nonneg (survival_nonneg u) n))
    have x := mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr u)
    have y := mul_le_mul_of_nonneg_left h₂ h
    change survival p ^ n * survival p * normSq (∑ j, together n (g j)) ≤
      (1-p) * weight p n (fun r => ∑ j, g j r) + p * ∑ j, weight p n (g j)
    unfold survival at *
    linarith only [x, y, h₃]

theorem scale (n : ℕ) (p : ℝ) (z : ℂ) (f : Paths) :
    weight p n (fun r => z * f r) = normSq z * weight p n f := by
  induction n generalizing f with
  | zero => exact map_mul _ _ _
  | succ n ih =>
    simp only [weight, ← mul_sum, ih]
    ring

/-- Explicitly sum over a new five-state hidden system at every contact.
At a fixed hidden output, all four visible histories still add coherently. -/
def unread (p : ℝ) : ℕ → Paths → ℝ
  | 0, f => normSq (f [])
  | n+1, f => ∑ k : Option Label, unread p n
      (fun r => ∑ j, tag p j k * f (j::r))

theorem indistinguishable {p : ℝ} (h : 0 ≤ p) (u : p ≤ 1) (n : ℕ) (f : Paths) :
    unread p n f = weight p n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [unread, Fintype.sum_option, weight]
    simp only [ih, tag, ite_mul, zero_mul, sum_ite_eq, mem_univ, if_true, ← mul_sum]
    simp only [scale, Complex.normSq_ofReal, Real.mul_self_sqrt (sub_nonneg.mpr u),
      Real.mul_self_sqrt h, ← mul_sum]

/-- Equal amplitude 1/4 per label, on each trial independently. -/
theorem repeated_pass (n : ℕ) (p : ℝ) :
    weight p n (fun _ => ((1:ℂ)/4)^n) = survival p ^ n := by
  induction n with
  | zero => simp [weight]
  | succ n ih =>
    have factor : (∑ _j : Label, ((1:ℂ)/4)^(n+1)) = ((1:ℂ)/4)^n := by
      simp only [Fin.sum_univ_four, pow_succ]
      ring
    have reduce : weight p n (fun _ => ((1:ℂ)/4)^(n+1)) =
        (1/16) * survival p ^ n := by
      rw [pow_succ', scale, ih]
      norm_num [Complex.normSq_div]
    rw [weight]
    simp only [factor, ih, reduce, Fin.sum_univ_four]
    unfold survival
    ring

/-- Probability of declaring 'coherent', with one path amplitude per
orthogonal accepting output mode. -/
def accept {E : Type*} [Fintype E] (p : ℝ) (n : ℕ) (f : E → Paths) :=
  ∑ e, weight p n (f e)

/-- Equal priors. All constraints on the physical tester except its path
expansion and the unit probability cap at p=0 can be dropped for this bound. -/
theorem decision {E : Type*} [Fintype E] {p : ℝ} (h : 0 ≤ p) (u : p ≤ 1)
    (n : ℕ) (f : E → Paths) (cap : accept 0 n f ≤ 1) :
    (accept 0 n f + (1 - accept p n f))/2 ≤ 1 - survival p ^ n / 2 := by
  have lower : survival p ^ n * accept 0 n f ≤ accept p n f := by
    unfold accept
    rw [mul_sum]
    exact sum_le_sum fun e _ => by rw [coherent]; exact unavoidable h u n (f e)
  have small : survival p ^ n ≤ 1 :=
    pow_le_one₀ (survival_nonneg u) (by unfold survival; linarith)
  linarith only [lower, mul_nonneg (sub_nonneg.mpr small) (sub_nonneg.mpr cap)]

theorem reaches (p : ℝ) (n : ℕ) :
    let f : Unit → Paths := fun _ _ => ((1:ℂ)/4)^n
    accept 0 n f = 1 ∧
    (accept 0 n f + (1 - accept p n f))/2 = 1 - survival p ^ n / 2 := by
  simp only [accept, repeated_pass]
  simp [survival]
  ring

end ClockNetwork.Passage
