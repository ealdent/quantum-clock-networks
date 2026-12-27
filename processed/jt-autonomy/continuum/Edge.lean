import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/- Real variable and limit steps for the continuum obstruction.
   Hypotheses about the operator algebra and vacuum are in the paper. -/
noncomputable section
open MeasureTheory Set Filter
namespace JTBoundary

def green (q x : ℝ) := min q x - q*x

theorem tip (q x : ℝ) (h : x ≤ q) : green q x = (1-q)*x := by
  unfold green
  rw [min_eq_right h]
  ring

theorem corner (q x : ℝ) (h : q ≤ x) : green q x = q*(1-x) := by
  unfold green
  rw [min_eq_left h]
  ring

/-- First slope A, last slope B, clock susceptibility r. -/
theorem susceptibility (M N A B r : ℝ)
    (a : A = M - N) (b : B = -N) (h : r = -A/2) :
    (A^2+B^2 = 4*r^2+B^2) ∧
    (A^2+B^2 = 0 ↔ M=0 ∧ N=0) := by
  constructor
  · rw [h]; ring
  · constructor
    · intro hs
      have ha : A = 0 := by nlinarith [sq_nonneg B]
      have hb : B = 0 := by nlinarith [sq_nonneg A]
      constructor <;> linarith
    · rintro ⟨hm, hn⟩
      simp [a,b,hm,hn]

/-- Equal response on two independent rays. -/
theorem bilateral (A B C D r : ℝ) (h : r = -(A+C)/2) :
    2*r^2 ≤ A^2+B^2+C^2+D^2 := by
  rw [h]
  nlinarith only [sq_nonneg (A-C), sq_nonneg B, sq_nonneg D]

/-- Exact logarithm from the cross-boundary part of the half-derivative norm.
    Even approximate slope retention above b suffices. -/
theorem collar (ε L b : ℝ) (pos : 0 < ε) (le : ε ≤ L)
    (d : ℝ → ℝ) (hb : ∀ x ∈ Icc ε L, b^2 ≤ d x ^ 2)
    (hi : IntervalIntegrable (fun x => d x ^ 2*x⁻¹) volume ε L) :
    b^2*Real.log (L/ε) ≤ (∫ x in ε..L, d x ^ 2*x⁻¹) := by
  have hcont : ContinuousOn (fun x : ℝ => b^2*x⁻¹) (uIcc ε L) := by
    rw [uIcc_of_le le]
    exact continuousOn_const.mul (continuousOn_id.inv₀ (fun x hx => (pos.trans_le hx.1).ne'))
  have hd : ∀ x ∈ uIcc ε L, HasDerivAt (fun y => b^2*Real.log y) (b^2*x⁻¹) x := by
    rw [uIcc_of_le le]
    intro x hx
    exact (Real.hasDerivAt_log (pos.trans_le hx.1).ne').const_mul (b^2)
  rw [Real.log_div (pos.trans_le le).ne' pos.ne', mul_sub,
      ← intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable (μ:=volume))]

  apply intervalIntegral.integral_mono_on le hcont.intervalIntegrable hi
  intro x hx
  exact mul_le_mul_of_nonneg_right (hb x hx) (inv_nonneg.mpr (pos.trans_le hx.1).le)

/-- At equal distances from a cut the change of current covariance
    is nonzero under every nonidentity one-sided dilation. -/
theorem kink (a : ℝ) (h : 0 < a) (ne : a ≠ 1) :
    a/(1+a)^2 < 1/4 := by
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  nlinarith only [sq_pos_of_ne_zero (sub_ne_zero.mpr ne)]

theorem separation (a : ℝ) (h : 0 < a) (ne : a ≠ 1) :
    ∃ r : ℝ, 0 < r ∧ ∀ x y : ℝ, |x-1| < r → |y-1| < r →
      a/(x+a*y)^2 < 1/(x+y)^2 := by
  let f : ℝ × ℝ → ℝ := fun p => a/(p.1+a*p.2)^2
  let g : ℝ × ℝ → ℝ := fun p => 1/(p.1+p.2)^2
  have hf : ContinuousAt f (1,1) := by
    unfold f
    exact continuousAt_const.div ((continuousAt_fst.add
      (continuousAt_const.mul continuousAt_snd)).pow 2) (by simp; positivity)
  have hg : ContinuousAt g (1,1) := by
    unfold g
    exact continuousAt_const.div ((continuousAt_fst.add
      continuousAt_snd).pow 2) (by norm_num)
  have ht : f (1,1) < g (1,1) := by
    simpa only [f,g, mul_one, show ((1:ℝ)+1)^2 = 4 by norm_num] using kink a h ne
  obtain ⟨r,hr,ball⟩ := Metric.eventually_nhds_iff.mp (hf.eventually_lt hg ht)
  refine ⟨r,hr,fun x y hx hy => ?_⟩
  apply ball (y := (x,y))
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  exact max_lt hx hy

/-- If all normal states agree on one scaling limit, a normal output
    state cannot realize a different limiting expectation. -/
theorem normal_obstruction {State : Type} (w : State → ℕ → ℝ)
    (a b : ℝ) (h : ∀ s, Tendsto (w s) atTop (nhds a))
    (ne : a ≠ b) : ¬ ∃ s, Tendsto (w s) atTop (nhds b) := by
  rintro ⟨s,hs⟩
  exact ne (tendsto_nhds_unique (h s) hs)

theorem kick (j k : ℝ) : ((j+k)^2 + (j-k)^2)/2 - j^2 = k^2 := by ring

#print axioms tip
#print axioms corner
#print axioms susceptibility
#print axioms bilateral
#print axioms collar
#print axioms kink
#print axioms separation
#print axioms normal_obstruction
#print axioms kick
/-- The derivatives of z = log q - log (1-q) give this Schwarzian. -/
theorem schwarzian (q : ℝ) (h : 0 < q) (g : q < 1) :
    let p := 1/q + 1/(1-q)
    let d := -1/q^2 + 1/(1-q)^2
    let t := 2/q^3 + 2/(1-q)^3
    t/p - (3:ℝ)/2 * (d/p)^2 = 1/(2*q^2*(1-q)^2) := by
  dsimp
  have hq : 0 < 1-q := by linarith
  have hp : 1/q + 1/(1-q) = 1/(q*(1-q)) := by
    field_simp
    ring
  rw [hp]
  field_simp
  ring

/-- The radial bound near zero in the mixed-frequency norm. -/
theorem low_radius : (∫ x in (0:ℝ)..1, x) = 1/2 := by
  have hd : ∀ x ∈ uIcc (0:ℝ) 1, HasDerivAt (fun y : ℝ => y^2/2) x x := by
    intro x _
    convert ((hasDerivAt_id' x).pow 2).div_const 2 using 1
    norm_num
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (continuous_id.intervalIntegrable _ _)]
  norm_num

/-- High-frequency part of the same radial bound is at most 1/2. -/
theorem high_radius (L : ℝ) (h : 1 ≤ L) :
    (∫ x in (1:ℝ)..L, (x^3)⁻¹) ≤ 1/2 := by
  have pos : ∀ x ∈ uIcc (1:ℝ) L, 0 < x := by
    rw [uIcc_of_le h]
    exact fun _ hx => zero_lt_one.trans_le hx.1
  have hd : ∀ x ∈ uIcc (1:ℝ) L,
      HasDerivAt (fun y : ℝ => - (y^2)⁻¹/2) ((x^3)⁻¹) x := by
    intro x hx
    have xp := pos x hx
    have d := ((hasDerivAt_id' x).pow 2).inv (by simp; positivity)
    convert d.neg.div_const 2 using 1
    simp only [Pi.pow_apply]
    field_simp
    ring
  have hf : ContinuousOn (fun x : ℝ => (x^3)⁻¹) (uIcc (1:ℝ) L) := by
    exact (continuousOn_id.pow 3).inv₀ (fun x hx => pow_ne_zero _ (pos x hx).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hf.intervalIntegrable]
  norm_num
  have : 0 < (L^2)⁻¹ := by have : 0 < L := by linarith
                           positivity
  linarith

#print axioms schwarzian
#print axioms low_radius
#print axioms high_radius
end JTBoundary
