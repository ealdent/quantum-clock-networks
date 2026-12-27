import Frontiers.path_capacity.extensions.DateMoments

/-! The central difference of a time-translated observable has a finite-step bound entirely in terms of the Bures length and a symmetric second moment. -/
namespace DateBit
open RemoteTime PathClock PathMoments Matrix Finset SignalInfo MeasureTheory Real
open scoped MatrixOrder ComplexOrder
noncomputable section
variable {d : ℕ}

open SignalRead

variable {P N S : CMat (Fin d)}

theorem increment (p : P.PosSemidef) (n : N.PosSemidef)
    (u : P.trace=1) (v : N.trace=1) (s : S.IsHermitian)
    {m L : ℝ} (r : 0 ≤ m) (b : m * turn P N ≤ L) (a : ℝ) :
    m*a*(value S P - value S N) ≤ L^2 +
      a^2/2 * (value (S*S) P + value (S*S) N) := by
  obtain ⟨Y,h,k⟩ := aligned (A := P) n
  have x := ket_unit (CFC.sqrt P) (by rw [PathMoments.square p,u])
  have y := ket_unit Y (by rw [h,v])
  have z := chord _ _ x y (z:=turn P N) (by
    rw [lift_trace,k,turn,cos_arccos (by linarith [root_ge P N]) (root_le p n u v)])
  have d := moment_change s (CFC.sqrt P) Y m a
  rw [PathMoments.square p,h] at d
  have c := pow_le_pow_left₀ (mul_nonneg r (arccos_nonneg _)) b 2
  rw [mul_pow] at c
  exact d.trans (add_le_add_right ((mul_le_mul_of_nonneg_left z (sq_nonneg m)).trans c) _)

variable (C : Clock d)

def span (s : ℝ) (A : CMat (Fin d)) := evolve C (-s) A - evolve C s A
def momentPair (s : ℝ) (A : CMat (Fin d)) := evolve C (-s) (A*A) + evolve C s (A*A)

theorem change_value (s : ℝ) (A P : CMat (Fin d)) :
    value (span C s A) P = value A (evolve C s P) - value A (evolve C (-s) P) := by
  rw [dual,dual C (-s),neg_neg]
  simp only [span,value,sub_mul,trace_sub,Complex.sub_re]

theorem both_value (s : ℝ) (A P : CMat (Fin d)) :
    value (momentPair C s A) P =
      value (A*A) (evolve C s P) + value (A*A) (evolve C (-s) P) := by
  rw [dual,dual C (-s),neg_neg]
  simp only [momentPair,value,add_mul,trace_add,Complex.add_re]

def half (n : ℕ) := (1/2:ℝ)/n

variable {C}

theorem Orbit.variation [NeZero d] (R : Orbit C) {L : ℝ} (b : R.path.budget L)
    (s : S.IsHermitian) (n : ℕ) (a : ℝ) (t : Interval) :
    (n:ℝ)*a*value (span C (half n) S) (R.state t) ≤ L^2 +
      a^2/2*value (momentPair C (half n) S) (R.state t) := by
  have m : (R.state t).PosSemidef := R.path.ps t
  have r (y : ℝ) : (evolve C y (R.state t)).trace = 1 :=
    (state_trace C y _).trans (R.path.tr t)
  have q := increment (state_pos C _ m) (state_pos C _ m) (r _) (r _) s
    (Nat.cast_nonneg n) (R.cost b n t) (-a)
  rw [change_value,both_value]
  unfold half
  linarith only [q]

end
end DateBit
