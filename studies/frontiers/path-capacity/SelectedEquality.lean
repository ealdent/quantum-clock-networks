import Frontiers.path_capacity.extensions.SelectedSpectrum

/-! For an optimal pure strategy with any admissible retention rate, even one saturating pair of times determines the two energy blocks. -/
namespace ChosenDate
open RemoteTime PathClock PathMoments Matrix Finset SignalInfo MeasureTheory Real
open scoped MatrixOrder ComplexOrder
noncomputable section
variable {d : ℕ}

open SignalRead DateBit

variable {C : Clock d} {L q r : ℝ}

structure Game (C : Clock d) (L q : ℝ) : Prop where
  lo : 0 < L
  hi : L ≤ π/2
  keep : 0 < q
  rate : q ≤ 1
  motion : C.source.budget L
  costly : step L q = L ∨ spaced C (step L q)

theorem physical (l : 0 < L) (v : L ≤ π/2) (p : 0 < q) (u : q ≤ 1)
    (m : q ≤ r) (b : C.source.budget L)
    {τ : Measure Interval} [IsProbabilityMeasure τ] (ok : possibleAt C τ r) :
    Game C L q := by
  refine ⟨l,v,p,u,b,?_⟩
  have k := valid l.le v p u
  rcases k.optimal with t|t|t
  · exact .inl t
  · exact (l.ne' t).elim
  have a : 0 ≤ 1+cos (step L q) := by linarith [neg_one_le_cos (step L q)]
  exact .inr (forced ok k.hi (t.trans (mul_le_mul_of_nonneg_right m a)))

namespace Game
variable [NeZero d] (H : Game C L q) {F G : CMat (Fin d)}
include H

theorem pair_limit (f : F.PosSemidef) (g : G.PosSemidef) (e : F+G=1) (a b : Interval) :
    value F (C.source.state a) - value F (C.source.state b) ≤ L * gain (step L q) := by
  have w := valid H.lo.le H.hi H.keep H.rate
  rcases H.costly with k|k
  · rw [k,gain,mul_div_cancel₀ _ H.lo.ne']
    linarith only [pointwise C.source H.lo.le H.hi H.motion f g e a b]
  have u := mul_le_mul_of_nonneg_right ((C.length_iff L).mp H.motion) (gain_pos w.pos w.hi).le
  linarith only [resolution w.pos w.hi k f g e a b,u]

theorem sharp (f : F.PosSemidef) (g : G.PosSemidef) (e : F+G=1) (a b : Interval)
    (z : L * gain (step L q) ≤ value F (C.source.state a) - value F (C.source.state b)) :
    C.spread = L ∧ |b.val-a.val| = 1 ∧ spectrum C L (step L q) := by
  have w := valid H.lo.le H.hi H.keep H.rate
  have s := (C.length_iff L).mp H.motion
  have t := (le_abs_self _).trans (fidelity (C.source.ps a) (C.source.ps b)
    (C.source.tr a) (C.source.tr b) f g e)
  rw [C.elapsed] at t
  have r := z.trans t
  have y : C.spread = L ∧ |b.val-a.val| = 1 ∧ fixedGap C (step L q) := by
    rcases H.costly with k|k
    · rw [k,gain,mul_div_cancel₀ _ H.lo.ne'] at r
      rw [k]
      exact fastest H.lo H.hi s (duration a b) r
    exact limited w.pos w.hi k (duration a b) H.lo s r
  exact ⟨y.1,y.2.1,shape H.lo w.pos y.1 y.2.2⟩

end Game

end
end ChosenDate
