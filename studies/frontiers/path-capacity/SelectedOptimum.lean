import Frontiers.path_capacity.extensions.SelectedAngle

/-! Sharp probability of a correct binary decision among retained pure signals. The target marginal before selection is the dephased initial state. The observer may retain more than required. -/
namespace ChosenDate
open RemoteTime PathClock PathMoments Matrix Finset SignalInfo MeasureTheory Real
open scoped MatrixOrder ComplexOrder
noncomputable section
variable {d : ℕ}

open SignalRead DateBit

variable {L x q r : ℝ}

def best (L q : ℝ) :=
  let l := min L (π/2)
  bound l (step l q)

theorem sender_case (L : ℝ) (v : L ≤ π/2) (k : q*(1+cos L) ≤ 1) :
    best L q = 1/2 + sin L/2 := by
  rw [best,min_eq_left v]
  by_cases a : L = 0
  · simp [bound,a]
  simp only [bound,step,if_neg a,if_pos k,gain,mul_div_cancel₀ _ a]

theorem all_kept (L : ℝ) (lo : 0 ≤ L) (v : L ≤ π/2) : best L 1 = 1/2 + L/π := by
  rw [best,min_eq_left v]
  rcases lo.eq_or_lt with rfl|l
  · simp [bound]
  have e : step L 1 = π/2 := at_boundary pi_div_two_pos le_rfl one_pos l v (by simp)
  simp only [bound,e,gain,sin_pi_div_two]
  ring

theorem above (L : ℝ) (h : π/2 ≤ L) (p : 0 < q) (u : q ≤ 1) : best L q = 1 := by
  rw [best,min_eq_right h]
  have v := valid pi_div_two_pos.le le_rfl p u
  change bound (π/2) (step (π/2) q) = 1
  rw [le_antisymm v.hi v.length,bound,gain,mul_div_cancel₀ _ pi_div_two_pos.ne',sin_pi_div_two]
  norm_num

theorem retained [NeZero d] (C : Clock d)
    (μ ν : Measure Interval) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (lo : 0 ≤ L) (p : 0 < q) (u : q ≤ 1) (m : q ≤ r)
    (l : C.source.budget L) (ok : possibleAt C (mixture μ ν) r)
    {F G : CMat (Fin d)} (f : F.PosSemidef) (g : G.PosSemidef) (e : F+G=1) :
    score (C.source.average μ) (C.source.average ν) F G ≤ best L q := by
  have a := unrestricted C.source μ ν lo l f g e
  rcases le_total L (π/2) with v|v
  · rw [min_eq_left v] at a
    rw [best,min_eq_left v]
    have z := valid lo v p u
    rcases z.optimal with k|k|k
    · exact upper μ ν lo z.pos z.hi (Or.inl k) l ok f g e
    · simpa [bound,k] using a
    have w : 0 ≤ 1+cos (step L q) := by linarith [neg_one_le_cos (step L q)]
    exact upper μ ν lo z.pos z.hi (Or.inr (k.trans (mul_le_mul_of_nonneg_right m w))) l ok f g e
  rw [min_eq_right v,sin_pi_div_two] at a
  rw [above L v p u]
  linarith

/-- The exact conditional optimum for a fair bit with a minimum kept fraction.
All q in (0,1] and all L ≥ 0, arbitrary finite dimension and Borel dates. -/
theorem maximum (L q : ℝ) (lo : 0 ≤ L) (p : 0 < q) (u : q ≤ 1) :
    let l := min L (π/2)
    let x := step l q
    let B := model l x
    B.source.budget L ∧
    possibleAt B (mixture (Measure.dirac start) (Measure.dirac finish)) q ∧
    (Axis.yes x).PosSemidef ∧ (Axis.no x).PosSemidef ∧ Axis.yes x + Axis.no x = 1 ∧
    score (B.source.average (Measure.dirac start)) (B.source.average (Measure.dirac finish))
      (Axis.yes x) (Axis.no x) = best L q ∧
    ∀ (n : ℕ) [NeZero n] (C : Clock n) (μ ν : Measure Interval)
      [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (F G : CMat (Fin n)) (r : ℝ),
      q ≤ r → C.source.budget L → possibleAt C (mixture μ ν) r →
      F.PosSemidef → G.PosSemidef → F+G=1 →
      score (C.source.average μ) (C.source.average ν) F G ≤ best L q := by
  intro l x B
  have a : 0 ≤ l := le_min lo pi_div_two_pos.le
  have v := valid a (min_le_right _ _) p u
  exact ⟨(B.length_iff L).mpr ((full_cost a v.pos v.length).le.trans (min_le_left _ _)),
    ends.symm ▸ prepare B (model_gap l x) p.le v.pos.le v.hi v.prepare,
    Axis.positive _,Axis.positive _,Axis.sum _,attained a v.pos v.length,
    fun _ _ C μ ν _ _ _ _ _ m b k f g e => retained C μ ν lo p u m b k f g e⟩

end
end ChosenDate
