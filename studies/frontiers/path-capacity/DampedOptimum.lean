import Frontiers.path_capacity.extensions.DampedPreparation

/-! The exact mixed qubit tradeoff. Every interior optimum is attained with a Bell pair and two equiprobable dates. Zero motion, the sender-limited region and saturation also have explicit strategies. -/
namespace MixedDate
open RemoteTime PathClock PathMoments Matrix Finset SignalInfo MeasureTheory Real
open scoped MatrixOrder ComplexOrder
noncomputable section
variable {C : Clock 2}

open SignalRead DateBit ChosenDate
open Filter Topology

def achieves (L q z : ℝ) : Prop :=
  ∃ (C : Clock 2) (R : Orbit C) (F G : CMat (Fin 2)), R.path.budget L ∧
    delivers R (mixture (Measure.dirac start) (Measure.dirac finish)) q (marginalState C) ∧
    F.PosSemidef ∧ G.PosSemidef ∧ F+G=1 ∧
    score (R.avg (Measure.dirac start)) (R.avg (Measure.dirac finish)) F G = z

/-- The lower strategy uses the dephased initial state as its marginal.
The upper quantifier even allows competitors with a different stationary marginal. -/
def optimum (L q z : ℝ) : Prop :=
  achieves L q z ∧
  ∀ (C : Clock 2) (R : Orbit C) (μ ν : Measure Interval)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (F G M : CMat (Fin 2)) (r : ℝ),
    q ≤ r → R.path.budget L → delivers R (mixture μ ν) r M →
    F.PosSemidef → G.PosSemidef → F+G=1 →
    score (R.avg μ) (R.avg ν) F G ≤ z

variable {L x a q : ℝ}

theorem design (l : 0 ≤ a) (v : a ≤ 1) (h : 0 < x) (z : x ≤ π/2)
    (p : 0 < q) (w : q*(1+a*cos x) ≤ 1) (k : a*x ≤ L) :
    achieves L q (1/2 + a/2*sin x) := by
  refine ⟨fast x,signal x a l v,Axis.yes x,Axis.no x,?_,supplied l v h z p w,
    Axis.positive _,Axis.positive _,Axis.sum _,score_pair l v x⟩
  rwa [motion,size,rotation h]

theorem Fit.maximum (H : Fit L q x) : optimum L q (bound L x) := by
  refine ⟨?_,fun _ _ μ ν _ _ _ _ _ _ m b k f g e => H.upper m k b μ ν f g e⟩
  have z : (L/x)*x ≤ L := (div_mul_cancel₀ _ H.pos.ne').le
  have w := design (div_nonneg H.lo.le H.pos.le) ((div_le_one H.pos).mpr H.length)
    H.pos H.hi H.keep H.ok z
  rwa [show bound L x = 1/2 + L/x/2*sin x by unfold bound gain;ring]

theorem edge (l : 0 ≤ L) (p : 0 < q) (u : q ≤ 1)
    (k : π/2 ≤ L ∨ q*(1+cos L) ≤ 1) :
    optimum L q (1/2 + sin (min L (π/2))/2) := by
  refine ⟨?_,fun _ R μ ν _ _ _ _ _ _ _ b _ f g e =>
    unrestricted R.path μ ν l b f g e⟩
  rcases l.eq_or_lt with h|h
  · have t := design (a:=0) le_rfl zero_le_one pi_div_two_pos le_rfl p (by simpa using u)
      (by simpa using l : 0*(π/2) ≤ L)
    simp only [← h] at t ⊢
    simpa [min_eq_left pi_div_two_pos.le] using t
  rcases le_total (π/2) L with g|g
  · rw [min_eq_right g]
    simpa only [one_div,sin_pi_div_two,mul_one] using
      design zero_le_one le_rfl pi_div_two_pos le_rfl p (by simpa using u)
        (by rwa [one_mul] : 1*(π/2) ≤ L)
  have r : q*(1+cos L) ≤ 1 := by
    rcases k with a|a
    · simpa [g.antisymm a] using u
    exact a
  rw [min_eq_left g,show sin L/2=1/2*sin L by ring]
  exact design (L:=L) zero_le_one le_rfl h g p
    (by simpa using r) (by simp)

end
end MixedDate
