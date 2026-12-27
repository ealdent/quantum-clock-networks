import Frontiers.path_capacity.extensions.SelectedLabels

/-! Necessary equality conditions across both branches. The retained rate itself must be tight once the requested fraction reaches the sender threshold. -/
namespace ChosenDate
open RemoteTime PathClock PathMoments Matrix Finset SignalInfo MeasureTheory Real
open scoped MatrixOrder ComplexOrder
noncomputable section
variable {d : ℕ}

open SignalRead DateBit

variable {C : Clock d} {L x q r : ℝ}

theorem actual (h : 0 < x) (v : x ≤ π/2) (s : spectrum C L x)
    {τ : Measure Interval} [IsProbabilityMeasure τ] (ok : possibleAt C τ r) :
    r*(1+cos x) ≤ 1 := by
  obtain ⟨a,b,_,e,_⟩ := s
  have n : b ≠ a := by intro t;rw [t] at e;linarith
  have w := centered τ (a.val-b.val) (by rw [e,abs_of_pos (by positivity)];linarith)
  rw [show |a.val-b.val|/2 = x by rw [e,abs_of_pos (by positivity)];ring] at w
  exact (mul_le_mul_of_nonneg_left (add_le_add_left w 1) ok.1).trans
    (pair ok n (-(a.val-b.val)/2))

/-- At every positive budget up to π/2 the labels, spectral support, population
product and actual usage follow from attaining the conditional optimum. -/
theorem exact [NeZero d] (μ ν : Measure Interval) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (l : 0 < L) (v : L ≤ π/2) (p : 0 < q) (u : q ≤ 1) (m : q ≤ r)
    (b : C.source.budget L) (ok : possibleAt C (mixture μ ν) r)
    {F G : CMat (Fin d)} (f : F.PosSemidef) (g : G.PosSemidef) (e : F+G=1)
    (z : score (C.source.average μ) (C.source.average ν) F G = best L q) :
    let x := step L q
    exactDates μ ν ∧ C.spread = L ∧ spectrum C L x ∧
    r*(1+cos x) ≤ 1 ∧ (1 ≤ q*(1+cos L) → r = q) := by
  intro x
  have y := valid l.le v p u
  have H := physical l v p u m b ok
  have w : L * gain x ≤ (∫ t, value F (C.source.state t) ∂μ) -
      ∫ t, value F (C.source.state t) ∂ν := by
    rw [born_average,born_average]
    rw [identity μ ν _ e,best,min_eq_left v] at z
    change 1/2 + _ = bound L x at z
    rw [bound] at z
    linarith only [z]
  obtain ⟨a,c,h,j,t⟩ := distribution μ ν _ (value_cont C.source F) _
    (H.pair_limit f g e) (fun a c t => (H.sharp f g e a c t).2.1) w
  obtain ⟨d1,d2,d3⟩ := H.sharp f g e a c t
  have k := actual y.pos y.hi d3 ok
  refine ⟨?_,d1,d3,k,fun n => ?_⟩
  · rcases opposite d2 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact .inl ⟨h,j⟩
    exact .inr ⟨h,j⟩
  have a : 1 ≤ q*(1+cos x) := by
    rcases y.optimal with w|w|w
    · unfold x; rwa [w]
    · exact (l.ne' w).elim
    exact w
  have j : 0 ≤ cos x := cos_nonneg_of_mem_Icc ⟨by linarith [show 0 < x from y.pos,pi_pos],y.hi⟩
  exact le_antisymm (le_of_mul_le_mul_right (k.trans a) (by positivity)) m

end
end ChosenDate
