import TorusCanonicalConditional

/-! # Pointwise tail control yields an integrable boundary error -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Quotient
open Filter Set MeasureTheory
open scoped Classical Topology InnerProductSpace ENNReal Real
open ADM.Gowdy.History (Dynamics Kin tests)
open AntiWick.Infinite (End neutral)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window continuum)
open Pair.Sample (IsPOVM ev)
open Pair.History (Experiment result valid_result record regular_flow uniform_prob
  uniform_window Concentrates BinLaw miss averaged observable_inner mismatch mismatch_meas uniform)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1400000

variable {s c a h ε C D N r l x : ℝ} {u : Atlas s c} (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
  (w : Window u a) {n : ℝ → ℕ}

variable {v : ℝ → ↥neutral} {E : (h : ℝ) → Fin (n h) → End}
  {d : (h : ℝ) → Fin (n h) → ℝ} {μ : Measure ℝ}
  {keep : (h : ℝ) → Fin (n h) → Prop} {g : ℝ → ℝ} {B : Set ℝ}


/-- One fixed system, fixed quantum parameter, every positive tolerance.
The statistical size N is independent of the POVM's number of outcomes. -/
def TailAt (v : ℝ → ↥neutral) (E : (h : ℝ) → Fin (n h) → End)
    (d : (h : ℝ) → Fin (n h) → ℝ) (h N C D : ℝ) : Prop :=
  ∀ (t : Reading a) (ε : ℝ), 0 < ε →
    ev (clockU (atPlanck β h) ρ w t.val (v h))
      (∑ i ∈ Finset.univ.filter (fun i => ε ≤ |t.val - d h i|), E h i) ≤
      C / (N * ε^2) + D/N

/-- The error cost in scale units. Dividing by a gives a probability. -/
def boundaryCost (a N C D : ℝ) := (C+1)*π/Real.sqrt N + a*(D/N)

namespace Shrinking

def wall (N l t : ℝ) := 1 / (1 + N * (t-l)^2)

theorem wall_nonneg (hN : 0 < N) (l t : ℝ) : 0 ≤ wall N l t := by
  unfold wall
  positivity

theorem wall_cont (hN : 0 < N) (l : ℝ) : Continuous (wall N l) :=
  continuous_const.div (by fun_prop) (fun _ => ne_of_gt (by positivity))

/-- No loss from the width of the guard region. The arctangent primitive
controls an endpoint uniformly, even if the bin touches the edge. -/
theorem wall_area (ha : 0 < a) (hN : 0 < N) (l : ℝ) :
    (∫ t in Icc (-a) a, wall N l t) ≤ π / Real.sqrt N := by
  let s := Real.sqrt N
  have hs : 0 < s := Real.sqrt_pos.mpr hN
  have hs2 : s^2 = N := Real.sq_sqrt hN.le
  let F (t : ℝ) := Real.arctan (s * (t-l)) / s
  have hder (t : ℝ) (_ : t ∈ uIcc (-a) a) : HasDerivAt F (wall N l t) t := by
    refine (((((hasDerivAt_id' t).sub_const l).const_mul s).arctan).div_const s).congr_deriv ?_
    rw [mul_pow,hs2,mul_one,mul_div_cancel_right₀ _ hs.ne']
    rfl
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by linarith : -a ≤ a),
    intervalIntegral.integral_eq_sub_of_hasDerivAt hder ((wall_cont hN l).intervalIntegrable _ _)]
  unfold F
  rw [← sub_div]
  exact div_le_div_of_nonneg_right (by
    linarith [Real.arctan_lt_pi_div_two (s*(a-l)),Real.neg_pi_div_two_lt_arctan (s*(-a-l))]) hs.le

/-- A classification error crosses at least one endpoint of a closed interval. -/
theorem displacement {t z : ℝ} (h : (t,z) ∈ Pair.History.mismatch (Icc l r)) :
    min |t-l| |t-r| ≤ |z-t| := by
  change t ∈ Icc l r ∧ z ∉ Icc l r ∨ z ∈ Icc l r ∧ t ∉ Icc l r at h
  simp only [mem_Icc,not_and_or,not_le] at h
  rcases h with ⟨⟨ht,ht'⟩,hz|hz⟩|⟨⟨hz,hz'⟩,ht|ht⟩
  · exact min_le_of_left_le (abs_le.mpr ⟨by linarith [neg_le_abs (z-t)],by linarith [neg_le_abs (z-t)]⟩)
  · exact min_le_of_right_le (abs_le.mpr ⟨by linarith [le_abs_self (z-t)],by linarith [le_abs_self (z-t)]⟩)
  · exact min_le_of_left_le (abs_le.mpr ⟨by linarith [le_abs_self (z-t)],by linarith [le_abs_self (z-t)]⟩)
  · exact min_le_of_right_le (abs_le.mpr ⟨by linarith [neg_le_abs (z-t)],by linarith [neg_le_abs (z-t)]⟩)

theorem likelihood_le {Q : Experiment} (H : Q.Valid) (l r t : ℝ) :
    Q.likelihood (Pair.History.mismatch (Icc l r)) t ≤ Q.tail (min |t-l| |t-r|) t := by
  rw [Experiment.likelihood,Experiment.tail,Finset.sum_filter]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases he : t ∈ Q.sectionAt (Pair.History.mismatch (Icc l r)) i
  · rw [Set.indicator_of_mem he,if_pos (displacement (t:=t) (z:=Q.out i) he)]
  rw [Set.indicator_of_notMem he]
  split <;> [exact H.nonneg t i;exact le_rfl]

private theorem capped {p u : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (hN : 0 < N)
    (hu : 0 ≤ u) (hp : p ≤ 1) (ht : 0 < u → p ≤ C/(N * u^2) + D/N) :
    p ≤ (C+1) * (1/(1+N*u^2)) + D/N := by
  have h1 : p-D/N ≤ 1 := by linarith [div_nonneg hD hN.le]
  have h2 : (p-D/N)*(N*u^2) ≤ C := by
    rcases hu.eq_or_lt with he|he
    · simpa [← he] using hC
    exact (le_div_iff₀ (by positivity : 0 < N*u^2)).mp (sub_le_iff_le_add.mpr (ht he))
  rw [← sub_le_iff_le_add,mul_one_div,le_div_iff₀ (by positivity : 0 < 1+N*u^2)]
  linarith

theorem walls {Q : Experiment} (H : Q.Valid) (hC : 0 ≤ C) (hD : 0 ≤ D) (hN : 0 < N)
    (l r t : ℝ) (ht : ∀ ε : ℝ, 0 < ε → Q.tail ε t ≤ C/(N*ε^2) + D/N) :
    Q.likelihood (Pair.History.mismatch (Icc l r)) t ≤
      (C+1) * (wall N l t + wall N r t) + D/N := by
  have hh := capped hC hD hN (le_min (abs_nonneg (t-l)) (abs_nonneg (t-r)))
    (H.likelihood_range (Pair.History.mismatch (Icc l r)) t).2
    (fun h => (likelihood_le H l r t).trans (ht _ h))
  refine hh.trans (add_le_add_right (mul_le_mul_of_nonneg_left ?_ (by positivity : 0 ≤ C+1)) _)
  rcases le_total |t-l| |t-r| with h|h
  · rw [min_eq_left h,sq_abs]
    exact le_add_of_nonneg_right (wall_nonneg hN r t)
  rw [min_eq_right h,sq_abs]
  exact le_add_of_nonneg_left (wall_nonneg hN l t)

#print axioms wall_nonneg
#print axioms wall_cont
#print axioms wall_area
#print axioms displacement
#print axioms likelihood_le
#print axioms walls
end Shrinking

end ADM.Quantum.Osgood.Quadratic.Canonical.Quotient
