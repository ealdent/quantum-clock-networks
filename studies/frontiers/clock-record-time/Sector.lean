import Frontiers.clock_record_time.Clock
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
A branch index includes the report, clock coordinate and any extra
purifying coordinates. For each branch S picks allowed system coordinates.
The target may depend on that branch. Only its squared mass on S is fixed.
-/
namespace SectorTest
open Finset
noncomputable section

variable {E I : Type*} [Fintype E] [Fintype I] [DecidableEq I]

def weight (s : Finset I) (x : I → ℂ) : ℝ := ∑ i ∈ s, ‖x i‖ ^ 2

def keeps (S : E → Finset I) (x : E → I → ℂ) : ℝ := ∑ e, weight (S e) (x e)

def pass (u x : E → I → ℂ) : ℝ := ∑ e, ‖∑ i, star (u e i) * x e i‖ ^ 2

def bound (p s : ℝ) : ℝ := (Real.sqrt (p*s) + Real.sqrt ((1-p)*(1-s)))^2

omit [Fintype I] [DecidableEq I] in
theorem weight_nonneg (s : Finset I) (x : I → ℂ) : 0 ≤ weight s x :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem split (s : Finset I) (x : I → ℂ) :
    weight s x + weight sᶜ x = weight univ x :=
  sum_add_sum_compl s _

theorem mass_split (S : E → Finset I) (x : E → I → ℂ) :
    keeps S x + keeps (fun e => (S e)ᶜ) x = keeps (fun _ => univ) x := by
  simp only [keeps, ← sum_add_distrib, split]

omit [Fintype I] [DecidableEq I] in
theorem branch (s : Finset I) (u x : I → ℂ) :
    ‖∑ i ∈ s, star (u i) * x i‖ ^ 2 ≤ weight s u * weight s x := by
  have t := norm_sum_le s (fun i => star (u i) * x i)
  simp only [norm_mul, norm_star] at t
  exact (pow_le_pow_left₀ (norm_nonneg _) t 2).trans
    (sum_mul_sq_le_sq_mul_sq s (fun i => ‖u i‖) (fun i => ‖x i‖))

theorem combine (a b : E → ℝ) (ha : ∀ e, 0 ≤ a e) (hb : ∀ e, 0 ≤ b e) :
    ∑ e, (Real.sqrt (a e) + Real.sqrt (b e))^2 ≤
      (Real.sqrt (∑ e, a e) + Real.sqrt (∑ e, b e))^2 := by
  have each (i : E) :
      (Real.sqrt (a i) + Real.sqrt (b i))^2 =
        a i + b i + 2 * (Real.sqrt (a i) * Real.sqrt (b i)) := by
    rw [add_sq, Real.sq_sqrt (ha i), Real.sq_sqrt (hb i)]
    ring
  simp only [each, sum_add_distrib, ← mul_sum]
  rw [add_sq, Real.sq_sqrt (sum_nonneg fun i _ => ha i),
    Real.sq_sqrt (sum_nonneg fun i _ => hb i)]
  linarith [Real.sum_sqrt_mul_sqrt_le univ ha hb]

/-- Post-processing, mixed preparations and discarded work registers are
allowed through arbitrary branch amplitudes. No product assumption on x. -/
theorem tradeoff (S : E → Finset I) (u x : E → I → ℂ) {p : ℝ}
    (norm : keeps (fun _ => univ) x = 1)
    (unit : ∀ e, weight univ (u e) = 1)
    (balanced : ∀ e, weight (S e) (u e) = p) :
    pass u x ≤ bound p (keeps S x) := by
  let a (e : E) := p * weight (S e) (x e)
  let b (e : E) := (1-p) * weight (S e)ᶜ (x e)
  have ac (e : E) :
      ‖∑ i ∈ S e, star (u e i) * x e i‖ ^ 2 ≤ a e := by
    simpa only [balanced] using branch (S e) (u e) (x e)
  have bc (e : E) :
      ‖∑ i ∈ (S e)ᶜ, star (u e i) * x e i‖ ^ 2 ≤ b e := by
    have off : weight (S e)ᶜ (u e) = 1 - p := by linarith [split (S e) (u e), unit e, balanced e]
    simpa only [off] using branch (S e)ᶜ (u e) (x e)
  have key (e : E) :
      ‖∑ i, star (u e i) * x e i‖ ^ 2 ≤ (Real.sqrt (a e) + Real.sqrt (b e)) ^ 2 := by
    rw [← sum_add_sum_compl (S e)]
    apply pow_le_pow_left₀ (norm_nonneg _)
    exact (norm_add_le _ _).trans (add_le_add (Real.le_sqrt_of_sq_le (ac e))
      (Real.le_sqrt_of_sq_le (bc e)))
  have rest : keeps (fun e => (S e)ᶜ) x = 1 - keeps S x := by
    linarith [mass_split S x]
  refine (sum_le_sum fun e (_ : e ∈ univ) => key e).trans ?_
  have result := combine a b (fun e => (sq_nonneg _).trans (ac e))
    (fun e => (sq_nonneg _).trans (bc e))
  unfold bound
  rw [← rest]
  simpa only [a, b, ← mul_sum, keeps] using result

theorem complement {p t : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    bound p t + (Real.sqrt (1-p)*Real.sqrt t - Real.sqrt p*Real.sqrt (1-t))^2 = 1 := by
  rw [bound, Real.sqrt_mul p0, Real.sqrt_mul (sub_nonneg.mpr p1)]
  calc
    _ = ((Real.sqrt p)^2 + (Real.sqrt (1-p))^2) *
        ((Real.sqrt t)^2 + (Real.sqrt (1-t))^2) := by ring
    _ = 1 := by rw [Real.sq_sqrt p0, Real.sq_sqrt (sub_nonneg.mpr p1),
                       Real.sq_sqrt t0, Real.sq_sqrt (sub_nonneg.mpr t1)]; ring

theorem unit_interval {p t : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    bound p t ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨sq_nonneg _, ?_⟩
  linarith [complement p0 p1 t0 t1,
    sq_nonneg (Real.sqrt (1-p)*Real.sqrt t - Real.sqrt p*Real.sqrt (1-t))]

theorem involution {p t : ℝ} (p0 : 0 ≤ p) (pt : p ≤ t) (t1 : t ≤ 1) :
    bound p (bound p t) = t := by
  have p1 := pt.trans t1
  have t0 := p0.trans pt
  have h : 0 ≤ Real.sqrt (1-p)*Real.sqrt t - Real.sqrt p*Real.sqrt (1-t) := by
    rw [sub_nonneg, ← Real.sqrt_mul p0, ← Real.sqrt_mul (sub_nonneg.mpr p1)]
    apply Real.sqrt_le_sqrt
    linarith
  have E := eq_sub_of_add_eq' (complement p0 p1 t0 t1)
  rw [bound, Real.sqrt_mul p0, Real.sqrt_mul (sub_nonneg.mpr p1), ← E,
    Real.sqrt_sq h, bound, Real.sqrt_mul p0, Real.sqrt_mul (sub_nonneg.mpr p1),
    Real.sqrt_sq (by positivity)]
  have aux : Real.sqrt p * (Real.sqrt p * Real.sqrt t + Real.sqrt (1-p)*Real.sqrt (1-t)) +
      Real.sqrt (1-p) * (Real.sqrt (1-p)*Real.sqrt t - Real.sqrt p*Real.sqrt (1-t)) =
      Real.sqrt t := by
    linear_combination Real.sqrt t * (Real.sq_sqrt p0) +
      Real.sqrt t * (Real.sq_sqrt (sub_nonneg.mpr p1))
  rw [aux, Real.sq_sqrt t0]

/-- Invert the high-score arm. Below the baseline p no such implication
holds for a required lower bound on the score. -/
theorem inverse {p s F : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) (pF : p ≤ F) (s0 : 0 ≤ s) (s1 : s ≤ 1)
    (test : F ≤ bound p s) : s ≤ bound p F := by
  have F1 := test.trans (unit_interval p0 p1 s0 s1).2
  have F0 := p0.trans pF
  by_contra! bad
  let c := Real.sqrt p
  let k := Real.sqrt (1-p)
  let a := Real.sqrt s
  let b := Real.sqrt (1-s)
  let f := Real.sqrt F
  let g := Real.sqrt (1-F)
  have c0 : 0 ≤ c := Real.sqrt_nonneg _
  have k0 : 0 ≤ k := Real.sqrt_nonneg _
  have kpos : 0 < k := by
    refine Real.sqrt_pos.mpr (sub_pos.mpr ?_)
    by_contra! h
    have he := le_antisymm p1 h
    have hf := le_antisymm F1 (h.trans pF)
    simp [he, hf, bound] at bad
    linarith
  have hA : (c*f + k*g)^2 < a^2 := by
    rw [show a^2 = s from Real.sq_sqrt s0]
    rwa [bound, Real.sqrt_mul p0, Real.sqrt_mul (sub_nonneg.mpr p1)] at bad
  have hB : b^2 < (k*f - c*g)^2 := by
    have e := complement p0 p1 F0 F1
    rw [bound, Real.sqrt_mul p0, Real.sqrt_mul (sub_nonneg.mpr p1)] at e
    change (c*f+k*g)^2 + (k*f-c*g)^2 = 1 at e
    rw [show b^2 = 1-s from Real.sq_sqrt (sub_nonneg.mpr s1)]
    rw [show a^2 = s from Real.sq_sqrt s0] at hA
    linarith
  have ab : c*f+k*g < a := by
    exact lt_of_not_ge (fun h => (not_le_of_gt hA)
      (pow_le_pow_left₀ (Real.sqrt_nonneg s) h 2))
  have ba : b < k*f-c*g := by
    have pos : 0 ≤ k*f-c*g := by
      dsimp [k, f, c, g]
      rw [sub_nonneg, ← Real.sqrt_mul p0, ← Real.sqrt_mul (sub_nonneg.mpr p1)]
      exact Real.sqrt_le_sqrt (by linarith)
    exact lt_of_not_ge (fun h => (not_le_of_gt hB) (pow_le_pow_left₀ pos h 2))
  have r : g < k*a-c*b := by
    have e : k*(c*f+k*g)-c*(k*f-c*g) = g := by
      have C : c^2 = p := Real.sq_sqrt p0
      have K : k^2 = 1-p := Real.sq_sqrt (sub_nonneg.mpr p1)
      linear_combination g * C + g * K
    linarith [mul_lt_mul_of_pos_left ab kpos, mul_le_mul_of_nonneg_left ba.le c0]
  have hlarge := pow_lt_pow_left₀ r (show 0 ≤ g from Real.sqrt_nonneg _) (by decide : 2 ≠ 0)
  have e := complement p0 p1 s0 s1
  change bound p s + (k*a-c*b)^2 = 1 at e
  rw [show g^2 = 1-F from Real.sq_sqrt (sub_nonneg.mpr F1)] at hlarge
  linarith

theorem exact_requires {p s : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) (s0 : 0 ≤ s) (s1 : s ≤ 1)
    (high : 1 ≤ bound p s) : s = p := by
  have e := complement p0 p1 s0 s1
  have h : (Real.sqrt (1-p)*Real.sqrt s - Real.sqrt p*Real.sqrt (1-s))^2 = 0 := by
    linarith [sq_nonneg (Real.sqrt (1-p)*Real.sqrt s - Real.sqrt p*Real.sqrt (1-s))]
  have r := sub_eq_zero.mp (sq_eq_zero_iff.mp h)
  rw [← Real.sqrt_mul (sub_nonneg.mpr p1), ← Real.sqrt_mul p0] at r
  have q := (Real.sqrt_inj (mul_nonneg (sub_nonneg.mpr p1) s0)
    (mul_nonneg p0 (sub_nonneg.mpr s1))).mp r
  linarith

end
end SectorTest
