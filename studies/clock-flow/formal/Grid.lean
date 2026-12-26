import ClockFlow.Sphere
import ClockFlow.SharpPulse

/-! A finite test gives a global phase-sensitive bound, even for
unequal spacings and noncommuting visible generators. -/
noncomputable section
namespace ClockFlow.Transport
open Set Real Finset
variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] {m a b : ℝ}
    {F : ℝ → Frames E G m} {S : Set ℝ}

def Test.point (S : Set ℝ) (x : ℝ) := x = 0 ∨ x = 1 ∨ x ∈ closure S

namespace Prediction
variable (P : Prediction F) (p : Test F S) (hm : 0 ≤ m)
include p hm

theorem piece (h : a < b) (r : P.regular a b) {u : G} (v : ‖u‖ = 1)
    (l : Test.point S a) (q : Test.point S b) :
    arc (P.errorPath u a) (P.errorPath u b) ≤ bend (m*(b-a)) := by
  have e := P.segment p hm h r v
  have j : P.scaled u a b 0 = P.errorPath u a := by simp [scaled]
  have k : P.scaled u a b 1 = P.errorPath u b := by simp [scaled]
  rw [← j,← k]
  apply e.deflection
  · rw [j,errorPath,P.unit,p.unit l,v]
  rw [k,errorPath,P.unit,p.unit q,v]

theorem grid (x : ℕ → ℝ) (n : ℕ) (l : x 0 = 0) (r : x n = 1)
    (known : ∀ i, i ≤ n → Test.point S (x i))
    (cells : ∀ i, i < n → x i < x (i+1) ∧ P.regular (x i) (x (i+1)))
    {u : G} (v : ‖u‖ = 1) :
    arc u (P.R 1 ((F 1).Z u)) ≤
      min π (∑ i ∈ range n, bend (m*(x (i+1)-x i))) := by
  have w := steps (fun i => P.errorPath u (x i)) n (fun i hi => by
    dsimp only
    rw [errorPath,P.unit,p.unit (known i hi),v])
  have e : P.errorPath u (x 0) = u := by rw [l,errorPath,p.first,P.initial]
  dsimp only at w
  rw [e,r] at w
  refine le_min (arccos_le_pi _) (w.trans (sum_le_sum ?_))
  intro i hi
  have d := mem_range.mp hi
  exact P.piece p hm (cells i d).1 (cells i d).2 v (known i d.le) (known (i+1) d)

theorem grid_error (x : ℕ → ℝ) (n : ℕ) (l : x 0 = 0) (r : x n = 1)
    (known : ∀ i, i ≤ n → Test.point S (x i))
    (cells : ∀ i, i < n → x i < x (i+1) ∧ P.regular (x i) (x (i+1)))
    {u : G} (v : ‖u‖ = 1) :
    ‖P.R 1 ((F 1).Z u)-u‖ ≤ (m^2/π)*∑ i ∈ range n, (x (i+1)-x i)^2 := by
  have k : ‖P.R 1 ((F 1).Z u)‖ = 1 := by rw [P.unit,p.last,v]
  apply (chord v k).trans
  apply (P.grid p hm x n l r known cells v).trans
  apply (min_le_right _ _).trans
  rw [mul_sum]
  refine sum_le_sum (fun i _ => ?_)
  exact (bend_quadratic _).trans_eq (by ring)

end Prediction
end ClockFlow.Transport
