import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Algebra.BigOperators.Pi

/- **A time costs entropy.** There are `N` clocks and anything else that is there. Clocks show a common time only if their hands agree. This page counts the states in which they agree. Their share among all states falls exponentially with the number of clocks. So a universe in which clocks show a time is in a very special condition. Its entropy is lower than the largest one by at least half the number of clocks times the square of the agreement. A low entropy is also what is needed for a direction of time. -/
namespace Costly
open scoped InnerProductSpace

theorem sinh_le {t : ℝ} (h : 0 ≤ t) : Real.sinh t ≤ t * Real.cosh t := by
  have d : ∀ x, HasDerivAt (fun x => x * Real.cosh x - Real.sinh x) (x * Real.sinh x) x := fun x => by
    have := ((hasDerivAt_id x).mul (Real.hasDerivAt_cosh x)).sub (Real.hasDerivAt_sinh x)
    convert this using 1
    simp
  have m : MonotoneOn (fun x => x * Real.cosh x - Real.sinh x) (Set.Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun x _ => (d x).continuousAt.continuousWithinAt) (fun x _ => (d x).differentiableAt.differentiableWithinAt) fun x hx => by
    rw [interior_Ici, Set.mem_Ioi] at hx
    rw [(d x).deriv]
    exact mul_nonneg hx.le (Real.sinh_nonneg_iff.mpr hx.le)
  have := m (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr h) h
  simp at this
  linarith

/-- The hyperbolic cosine lies below a bell curve turned upside down. -/
theorem cosh_le (t : ℝ) : Real.cosh t ≤ Real.exp (t ^ 2 / 2) := by
  wlog h : 0 ≤ t generalizing t
  · have := this (-t) (by linarith)
    rwa [Real.cosh_neg, neg_sq] at this
  have d : ∀ x, HasDerivAt (fun x => Real.cosh x * Real.exp (-(x ^ 2 / 2))) (Real.exp (-(x ^ 2 / 2)) * (Real.sinh x - x * Real.cosh x)) x := fun x => by
    have e : HasDerivAt (fun x : ℝ => -(x ^ 2 / 2)) (-x) x := by
      have := ((hasDerivAt_pow 2 x).div_const 2).neg
      convert this using 1
      simp
    convert (Real.hasDerivAt_cosh x).mul e.exp using 1
    ring
  have m : AntitoneOn (fun x => Real.cosh x * Real.exp (-(x ^ 2 / 2))) (Set.Ici 0) := antitoneOn_of_deriv_nonpos (convex_Ici 0) (fun x _ => (d x).continuousAt.continuousWithinAt) (fun x _ => (d x).differentiableAt.differentiableWithinAt) fun x hx => by
    rw [interior_Ici, Set.mem_Ioi] at hx
    rw [(d x).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr (sinh_le hx.le))
  have := m (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr h) h
  simp only [Real.cosh_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, neg_zero, Real.exp_zero, mul_one] at this
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)] at this
  exact this

/-- For one clock. The positions `s` of its hand have values `x s` between minus one and one, and they add up to zero. -/
theorem one_clock {σ : Type*} [Fintype σ] {x : σ → ℝ} (unit : ∀ s, |x s| ≤ 1) (zero : ∑ s, x s = 0) (t : ℝ) : ∑ s, Real.exp (t * x s) ≤ Fintype.card σ * Real.exp (t ^ 2 / 2) := by
  have each : ∀ s, Real.exp (t * x s) ≤ Real.cosh t + x s * Real.sinh t := fun s => by
    obtain ⟨a, b⟩ := abs_le.mp (unit s)
    have c := convexOn_exp.2 (Set.mem_univ t) (Set.mem_univ (-t)) (show 0 ≤ (1 + x s) / 2 by linarith) (show 0 ≤ (1 - x s) / 2 by linarith) (by ring)
    simp only [smul_eq_mul] at c
    rw [show (1 + x s) / 2 * t + (1 - x s) / 2 * -t = t * x s by ring] at c
    rw [Real.cosh_eq, Real.sinh_eq]
    linarith
  calc _ ≤ ∑ s, (Real.cosh t + x s * Real.sinh t) := Finset.sum_le_sum fun s _ => each s
    _ = Fintype.card σ * Real.cosh t := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, zero, zero_mul, add_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ _ := by gcongr; exact cosh_le t

variable {ι σ ρ : Type*} [Fintype ι] [DecidableEq ι] [Fintype σ] [Fintype ρ]

/-- The average hand of all clocks, when each clock `i` has its hand at the position `w i`. -/
noncomputable def average (x : ι → σ → ℝ) (w : ι → σ) : ℝ := (∑ i, x i (w i)) / Fintype.card ι

theorem all_clocks {x : ι → σ → ℝ} (unit : ∀ i s, |x i s| ≤ 1) (zero : ∀ i, ∑ s, x i s = 0) (l : ℝ) : ∑ w : ι → σ, Real.exp (l * ∑ i, x i (w i)) ≤ (Fintype.card σ : ℝ) ^ Fintype.card ι * Real.exp (Fintype.card ι * (l ^ 2 / 2)) := by
  have e : ∀ w : ι → σ, Real.exp (l * ∑ i, x i (w i)) = ∏ i, Real.exp (l * x i (w i)) := fun w => by rw [Finset.mul_sum, Real.exp_sum]
  simp only [e]
  rw [← Fintype.prod_sum (fun i s => Real.exp (l * x i s))]
  calc _ ≤ ∏ _i : ι, ((Fintype.card σ : ℝ) * Real.exp (l ^ 2 / 2)) := Finset.prod_le_prod (fun i _ => Finset.sum_nonneg fun s _ => (Real.exp_pos _).le) fun i _ => one_clock (unit i) (zero i) l
    _ = _ := by rw [Finset.prod_const, Finset.card_univ, mul_pow, ← Real.exp_nat_mul]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- What the average hand shows in the state `v`. The states `b (w, r)` are those in which every hand has a sharp position. -/
noncomputable def hand (b : OrthonormalBasis ((ι → σ) × ρ) ℂ V) (x : ι → σ → ℝ) (v : V) : ℝ := ∑ k, ‖⟪b k, v⟫_ℂ‖ ^ 2 * average x k.1

/-- **Few states have clocks that agree.** Take any list of different states in which the average hand is at least `s`. Its length is at most the number of all states times `exp (-N * s² / 2)`. -/
theorem few [Nonempty ι] (b : OrthonormalBasis ((ι → σ) × ρ) ℂ V) {x : ι → σ → ℝ} (unit : ∀ i s, |x i s| ≤ 1) (zero : ∀ i, ∑ s, x i s = 0) {J : Type*} [Fintype J] {v : J → V} (differ : Orthonormal ℂ v) {s : ℝ} (s0 : 0 ≤ s) (agree : ∀ j, s ≤ hand b x (v j)) :
    (Fintype.card J : ℝ) ≤ Fintype.card ((ι → σ) × ρ) * Real.exp (-(Fintype.card ι * s ^ 2 / 2)) := by
  have n0 : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  set N : ℝ := (Fintype.card ι : ℝ) with hN
  have jensen : ∀ j, Real.exp (N * s ^ 2) ≤ ∑ k, ‖⟪b k, v j⟫_ℂ‖ ^ 2 * Real.exp (s * ∑ i, x i (k.1 i)) := fun j => by
    have one : ∑ k, ‖⟪b k, v j⟫_ℂ‖ ^ 2 = 1 := by rw [b.sum_sq_norm_inner_right, differ.1 j, one_pow]
    have c := convexOn_exp.map_sum_le (t := Finset.univ) (w := fun k => ‖⟪b k, v j⟫_ℂ‖ ^ 2) (p := fun k => s * ∑ i, x i (k.1 i)) (fun k _ => sq_nonneg _) one (fun _ _ => Set.mem_univ _)
    simp only [smul_eq_mul] at c
    refine le_trans (Real.exp_le_exp.mpr ?_) c
    have a := mul_le_mul_of_nonneg_left (agree j) (mul_nonneg n0.le s0)
    calc N * s ^ 2 = N * s * s := by ring
      _ ≤ _ := a
      _ = _ := by
        rw [hand, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [average, ← hN]
        field_simp
  have bessel : ∀ k, ∑ j, ‖⟪b k, v j⟫_ℂ‖ ^ 2 ≤ 1 := fun k => by
    have h := differ.sum_inner_products_le (b k) (s := Finset.univ)
    rw [b.orthonormal.1 k, one_pow] at h
    exact (Finset.sum_congr rfl fun j _ => by rw [norm_inner_symm]).trans_le h
  have total : (Fintype.card J : ℝ) * Real.exp (N * s ^ 2) ≤ Fintype.card ((ι → σ) × ρ) * Real.exp (N * (s ^ 2 / 2)) := by
    calc _ = ∑ _j : J, Real.exp (N * s ^ 2) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ ∑ j, ∑ k, ‖⟪b k, v j⟫_ℂ‖ ^ 2 * Real.exp (s * ∑ i, x i (k.1 i)) := Finset.sum_le_sum fun j _ => jensen j
      _ = ∑ k, (∑ j, ‖⟪b k, v j⟫_ℂ‖ ^ 2) * Real.exp (s * ∑ i, x i (k.1 i)) := by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ => by rw [Finset.sum_mul]
      _ ≤ ∑ k : (ι → σ) × ρ, Real.exp (s * ∑ i, x i (k.1 i)) := Finset.sum_le_sum fun k _ => mul_le_of_le_one_left (Real.exp_pos _).le (bessel k)
      _ = Fintype.card ρ * ∑ w : ι → σ, Real.exp (s * ∑ i, x i (w i)) := by rw [Fintype.sum_prod_type, Finset.mul_sum]; exact Finset.sum_congr rfl fun w _ => by simp
      _ ≤ Fintype.card ρ * ((Fintype.card σ : ℝ) ^ Fintype.card ι * Real.exp (N * (s ^ 2 / 2))) := by gcongr; exact all_clocks unit zero s
      _ = _ := by rw [Fintype.card_prod, Fintype.card_fun]; push_cast; ring
  have e : Real.exp (N * (s ^ 2 / 2)) = Real.exp (-(N * s ^ 2 / 2)) * Real.exp (N * s ^ 2) := by rw [← Real.exp_add]; congr 1; ring
  rw [e, ← mul_assoc] at total
  exact le_of_mul_le_mul_right total (Real.exp_pos _)

/-- **The price of a time in entropy.** The entropy of a condition is the logarithm of the number of different states in it. If the clocks agree up to `s` in all of these states, the entropy is below the largest one by at least `N * s² / 2`. -/
theorem price [Nonempty ι] (b : OrthonormalBasis ((ι → σ) × ρ) ℂ V) {x : ι → σ → ℝ} (unit : ∀ i s, |x i s| ≤ 1) (zero : ∀ i, ∑ s, x i s = 0) {J : Type*} [Fintype J] [Nonempty J] {v : J → V} (differ : Orthonormal ℂ v) {s : ℝ} (s0 : 0 ≤ s) (agree : ∀ j, s ≤ hand b x (v j)) :
    Real.log (Fintype.card J) ≤ Real.log (Fintype.card ((ι → σ) × ρ)) - Fintype.card ι * s ^ 2 / 2 := by
  have f := few b unit zero differ s0 agree
  have j : (0 : ℝ) < Fintype.card J := by exact_mod_cast Fintype.card_pos
  have w : (0 : ℝ) < Fintype.card ((ι → σ) × ρ) := by
    by_contra h
    exact absurd (j.trans_le f) (not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg (not_lt.mp h) (Real.exp_pos _).le))
  have l := Real.log_le_log j f
  rwa [Real.log_mul w.ne' (Real.exp_pos _).ne', Real.log_exp, ← sub_eq_add_neg] at l

#print axioms sinh_le
#print axioms cosh_le
#print axioms one_clock
#print axioms all_clocks
#print axioms few
#print axioms price
end Costly
