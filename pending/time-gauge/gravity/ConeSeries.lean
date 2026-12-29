import ConeBound
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! # Local uniform convergence on the entire characteristic plane -/
noncomputable section
namespace ADM.Cone
open MeasureTheory Set Filter
open scoped Interval Topology
set_option maxHeartbeats 850000

theorem bounded {F : Field} (hc : Continuous F) (a b : ℝ) :
    ∃ C, 0 ≤ C ∧ Bound a b C F := by
  obtain ⟨C,h⟩ := ((isCompact_Icc (a := a) (b := b)).prod
    (isCompact_Icc (a := a) (b := b))).exists_bound_of_continuousOn hc.continuousOn
  exact ⟨max C 0, le_max_right _ _, fun x hx y hy =>
    (h (x,y) ⟨hx,hy⟩).trans (le_max_left _ _)⟩

def major (C M R : ℝ) (n : ℕ) := (M * R^2)^n / (n.factorial:ℝ) * C

theorem major_sum (C M R : ℝ) : Summable (major C M R) :=
  (Real.summable_pow_div_factorial (M * R^2)).mul_right C

theorem box_bound {P D : Field} {a b C M : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hp : Bound a b M P) (hd : Bound a b C D) (n : ℕ) : Bound a b (major C M (b-a) n)
      (term P D n) := by
  intro x hx y hy
  refine (term_bound hM hp hd n hx hy).trans ?_
  have hxy : |x-y| ≤ b-a := abs_le.mpr ⟨by linarith [hx.1,hy.2], by linarith [hx.2,hy.1]⟩
  have hf : (n.factorial:ℝ) ≤ ((2*n).factorial:ℝ) := by
    exact_mod_cast Nat.factorial_le (show n ≤ 2*n by omega)
  rw [major, mul_pow, ← pow_mul,
    show M^n * (b-a)^(2*n)/(n.factorial:ℝ)*C =
      C * M^n/(n.factorial:ℝ) * (b-a)^(2*n) by ring]
  gcongr

def series (P D : Field) (p : ℝ × ℝ) := ∑' n, term P D n p

variable {P D : Field} (hp : Continuous P) (hd : Continuous D)
include hp hd

theorem uniform_bound (a b : ℝ) :
    ∃ d : ℕ → ℝ, Summable d ∧ ∀ n, Bound a b (d n) (term P D n) := by
  obtain ⟨M,hM,hm⟩ := bounded hp a b
  obtain ⟨C,hC,hc⟩ := bounded hd a b
  exact ⟨_,major_sum C M (b-a),box_bound hC hM hm hc⟩

theorem summable (p : ℝ × ℝ) : Summable (fun n => term P D n p) := by
  obtain ⟨d,hs,h⟩ := uniform_bound hp hd (min p.1 p.2) (max p.1 p.2)
  apply Summable.of_norm_bounded hs
  intro n
  exact h n _ left_mem_uIcc _ right_mem_uIcc

theorem series_cont : Continuous (series P D) := by
  rw [continuous_iff_continuousAt]
  intro p
  let a := min p.1 p.2 - 1
  let b := max p.1 p.2 + 1
  have hx : Icc a b ∈ 𝓝 p.1 := Icc_mem_nhds
    (by unfold a; linarith [min_le_left p.1 p.2])
    (by unfold b; linarith [le_max_left p.1 p.2])
  have hy : Icc a b ∈ 𝓝 p.2 := Icc_mem_nhds
    (by unfold a; linarith [min_le_right p.1 p.2])
    (by unfold b; linarith [le_max_right p.1 p.2])
  obtain ⟨d,hs,h⟩ := uniform_bound hp hd a b
  have hc : ContinuousOn (series P D) (Icc a b ×ˢ Icc a b) :=
    continuousOn_tsum (fun n => (term_cont hp hd n).continuousOn) hs
      (fun n q hq => h n _ hq.1 _ hq.2)
  exact hc.continuousAt (prod_mem_nhds hx hy)

#print axioms bounded
#print axioms box_bound
#print axioms uniform_bound
#print axioms summable
#print axioms series_cont
end ADM.Cone
