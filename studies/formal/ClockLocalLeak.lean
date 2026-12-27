import Formal.ClockOrderPower
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Which-lab information in discarded local records. The two branches
carry normalized pure record amplitudes in a common orthonormal basis.
The index may contain several records, including a retained bath label.
The error uses equal route priors and counts every label. -/
noncomputable section
namespace ClockNetwork.LocalLeak
open scoped ComplexConjugate
open Finset Real OrderBound OrderLink

variable {I : Type*} [Fintype I] (f g : I → ℂ)

def mass (x : I → ℂ) : ℝ := ∑ i, ‖x i‖^2
def overlap : ℂ := ∑ i, f i * conj (g i)
def affinity : ℝ := ∑ i, ‖f i‖ * ‖g i‖

/-- A single off-diagonal entry of the reduced state. The amplitudes a,b
may include arbitrary spectator indices outside the ignored registers. -/
theorem trace_entry (a b : ℂ) :
    ∑ i, (a * f i) * conj (b * g i) = a * conj b * overlap f g := by
  rw [overlap, mul_sum]
  exact sum_congr rfl fun i _ => by rw [map_mul]; ring

theorem shared (h : mass f = 1) : overlap f f = 1 := by
  simp only [overlap, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [← Complex.ofReal_sum, ← mass, h, Complex.ofReal_one]

/-- A disjoint laboratory flag remains perfectly informative even when
the rest of the record amplitudes are arbitrary. -/
theorem disjoint (h : ∀ i, f i = 0 ∨ g i = 0) : overlap f g = 0 := by
  apply sum_eq_zero
  intro i _
  rcases h i with e|e <;> simp [e]

theorem modulus : ‖overlap f g‖ ≤ affinity f g := by
  unfold overlap affinity
  simpa only [norm_mul, Complex.norm_conj] using norm_sum_le univ (fun i => f i * conj (g i))

/-- A decoder returns false on a guess of the f route. -/
def error (guess : I → Bool) : ℝ :=
  (∑ i, if guess i then ‖f i‖^2 else ‖g i‖^2) / 2

theorem information (hf : mass f = 1) (hg : mass g = 1) (guess : I → Bool) :
    affinity f g ^ 2 + (1 - 2 * error f g guess)^2 ≤ 1 := by
  let right := fun i => if guess i then ‖g i‖ else ‖f i‖
  let wrong := fun i => if guess i then ‖f i‖ else ‖g i‖
  have cross : ∑ i, right i * wrong i = affinity f g := by
    apply sum_congr rfl
    intro i _
    unfold right wrong
    split <;> ring
  have loss : ∑ i, wrong i ^ 2 = 2 * error f g guess := by
    unfold error
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    apply sum_congr rfl
    intro i _
    unfold wrong
    split <;> rfl
  have total : (∑ i, right i ^ 2) + (∑ i, wrong i ^ 2) = 2 := by
    calc
      _ = mass f + mass g := by
        unfold mass
        rw [← sum_add_distrib, ← sum_add_distrib]
        apply sum_congr rfl
        intro i _
        unfold right wrong
        split <;> ring
      _ = _ := by rw [hf,hg]; norm_num
  have h := sum_mul_sq_le_sq_mul_sq univ right wrong
  rw [cross, eq_sub_of_add_eq total, loss] at h
  linarith

theorem tradeoff (hf : mass f = 1) (hg : mass g = 1) (guess : I → Bool) :
    ‖overlap f g‖ ^ 2 + (1 - 2 * error f g guess)^2 ≤ 1 := by
  have le := pow_le_pow_left₀ (norm_nonneg _) (modulus f g) 2
  exact (add_le_add_right le _).trans (information f g hf hg guess)

theorem perfect (hf : mass f = 1) (hg : mass g = 1)
    {guess : I → Bool} (he : error f g guess = 0) : overlap f g = 0 := by
  have h := tradeoff f g hf hg guess
  rw [he] at h
  exact norm_eq_zero.mp (by nlinarith)

/-- A calibrated real visibility v may be the real part of the overlap,
or its magnitude after phase compensation. -/
theorem score_bound (hf : mass f = 1) (hg : mass g = 1) (guess : I → Bool)
    {v r s : ℝ} (hv : |v| ≤ ‖overlap f g‖) (unit : r^2+s^2=1) :
    score (game v r s) ≤ 3/2 + √(1+4*error f g guess*(1-error f g guess))/4 := by
  have h := pow_le_pow_left₀ (abs_nonneg _) hv 2
  rw [sq_abs] at h
  have h' : 1+v^2 ≤ 1+4*error f g guess*(1-error f g guess) := by
    linarith [tradeoff f g hf hg guess]
  exact (OrderPower.ceiling v r s unit).trans
    (add_le_add_left (div_le_div_of_nonneg_right (sqrt_le_sqrt h') (by norm_num : (0:ℝ) ≤ 4)) _)

/-- Above the definite-order ceiling at the standard angles, even a
decoder of an ignored record must fail on more than 4.49% of trials. -/
theorem record_floor (hf : mass f = 1) (hg : mass g = 1) (guess : I → Bool)
    {v : ℝ} (hv : v ≤ ‖overlap f g‖)
    (win : 7/4 < score (game v (1/√2) (1/√2))) :
    (1-√(2*√2-2))/2 < error f g guess := by
  have p : 0 < √2 := by positivity
  rw [score_eq, OrderEcho.prediction] at win
  have b : 1 < (1+v)/√2 := by rw [add_div, mul_one_div] at *; linarith
  have lo : √2 - 1 < ‖overlap f g‖ := by
    rw [lt_div_iff₀ p] at b
    linarith
  have h₂ := sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have a : 1 < √2 := by nlinarith
  have l : (1 - 2 * error f g guess)^2 < 2*√2-2 := by
    nlinarith [tradeoff f g hf hg guess, sq_nonneg (‖overlap f g‖-(√2-1))]
  have m := sq_sqrt (show 0 ≤ 2*√2-2 by linarith)
  nlinarith [sqrt_nonneg (2*√2-2)]

/-- Two possible labels attain the information boundary at every error,
including the perfectly shared and perfectly disjoint limits. -/
def labels (e : ℝ) (d i : Bool) : ℂ := if d=i then ↑(√(1-e)) else ↑(√e)

theorem sharp {e : ℝ} (he : 0 ≤ e) (he' : e ≤ 1) :
    let f := labels e false
    let g := labels e true
    mass f = 1 ∧ mass g = 1 ∧ error f g id = e ∧
      ‖overlap f g‖ ^ 2 + (1 - 2 * e)^2 = 1 := by
  have h : 0 ≤ 1-e := by linarith
  have hh : overlap (labels e false) (labels e true) = ↑(2 * √e * √(1-e)) := by
    simp [overlap, labels]
    ring
  dsimp only
  rw [hh]
  simp [mass, error, labels, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sqrt_nonneg _), mul_pow, sq_sqrt h, sq_sqrt he]
  ring

/-- At the fixed axes used for the two local preparations. -/
theorem local_floor (hf : mass f = 1) (hg : mass g = 1) (guess : I → Bool)
    {v : ℝ} (hv : v ≤ ‖overlap f g‖)
    (win : 7/4 < score (game v (7/25) (24/25))) :
    (4-√7)/8 < error f g guess := by
  rw [score_eq, OrderEcho.prediction] at win
  have lo : 3/4 < ‖overlap f g‖ := by linarith
  have b : (1 - 2 * error f g guess)^2 < 7/16 := by
    nlinarith [tradeoff f g hf hg guess]
  nlinarith [sq_sqrt (show (0:ℝ) ≤ 7 by norm_num), sqrt_nonneg (7:ℝ)]

end ClockNetwork.LocalLeak
