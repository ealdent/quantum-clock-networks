import Frontiers.path_capacity.extensions.SineCap

/-! Every active energy pair pays for its contribution to distinguishability out of the same variance budget. Degeneracy and unoccupied levels contribute zero. -/
namespace ChosenDate
open RemoteTime PathClock PathMoments Matrix Finset SignalInfo MeasureTheory Real
open scoped MatrixOrder ComplexOrder
noncomputable section
variable {d : ℕ}

open SignalRead DateBit

def spaced (C : Clock d) (x : ℝ) : Prop :=
  ∀ i j, 0 < C.p i → 0 < C.p j → C.energy i ≠ C.energy j →
    x ≤ |(C.energy j-C.energy i)/2|

variable {C : Clock d} {x t : ℝ}

theorem forced {μ : Measure Interval} [IsProbabilityMeasure μ] {q : ℝ}
    (ok : possibleAt C μ q) (v : x ≤ π/2) (k : 1 ≤ q*(1+cos x)) : spaced C x :=
  fun _ _ a b n => gap ok v k a b n

def term (C : Clock d) (t : ℝ) (i j : Fin d) :=
  2 * (C.p i*C.p j) * sin ((C.energy j-C.energy i)*t/2)^2

def ceiling (C : Clock d) (x : ℝ) (i j : Fin d) :=
  2 * (C.p i*C.p j) * ((C.energy j-C.energy i)/2)^2 * gain x ^ 2

theorem across (h : 0 < x) (v : x ≤ π/2) (k : spaced C x) (u : |t| ≤ 1) (i j : Fin d) :
    term C t i j ≤ ceiling C x i j := by
  unfold term ceiling
  rcases (C.pos i).eq_or_lt with a|a
  · simp [← a]
  rcases (C.pos j).eq_or_lt with b|b
  · simp [← b]
  by_cases n : C.energy i = C.energy j
  · simp [n]
  have l := cap h v u (k i j a b n)
  have m := pow_le_pow_left₀ (abs_nonneg _) l 2
  rw [sq_abs,mul_pow,sq_abs,div_mul_eq_mul_div] at m
  rw [mul_assoc (2 * _)]
  exact mul_le_mul_of_nonneg_left m (by positivity)

theorem summed (C : Clock d) (x : ℝ) :
    (∑ i, ∑ j, ceiling C x i j) = (C.spread*gain x)^2 := by
  rw [mul_pow,Clock.spread,sq_sqrt C.variance_pos,← C.two_draws]
  simp only [ceiling,Finset.sum_mul]

theorem whole (h : 0 < x) (v : x ≤ π/2) (k : spaced C x) (u : |t| ≤ 1) :
    sin (C.distance t) ≤ C.spread * gain x := by
  have r : sin (C.distance t)^2 ≤ (C.spread * gain x)^2 := by
    rw [C.sine_squared,← summed]
    exact sum_le_sum fun i _ => sum_le_sum fun j _ => across h v k u i j
  exact le_of_sq_le_sq r (mul_nonneg (sqrt_nonneg _) (gain_pos h v).le)

theorem duration (a b : Interval) : |b.val-a.val| ≤ 1 :=
  abs_le.mpr ⟨by linarith [b.property.1,a.property.2],by linarith [a.property.1,b.property.2]⟩

theorem resolution [NeZero d] (h : 0 < x) (v : x ≤ π/2) (k : spaced C x)
    {F G : CMat (Fin d)} (f : F.PosSemidef) (g : G.PosSemidef) (e : F+G=1)
    (a b : Interval) :
    value F (C.source.state a) ≤ value F (C.source.state b) + C.spread * gain x := by
  have r := fidelity (C.source.ps a) (C.source.ps b) (C.source.tr a) (C.source.tr b) f g e
  rw [C.elapsed] at r
  linarith only [((le_abs_self _).trans r).trans (whole h v k (duration a b))]

end
end ChosenDate
