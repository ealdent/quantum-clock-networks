import ClockFlow.GoldenSpikes

/-! The speed of a return is bounded by both the support width
and the total error energy. Only finitely many samples enter. -/
noncomputable section
namespace ClockFlow.Golden
open Finset
variable {a x y r : ℝ} {n j : ℕ}
open MeasureTheory
variable {D : ℝ} {H : ℝ → ℝ}

theorem Size.trade (s : Size r) (v : ℝ) (d : 0 ≤ v) :
    40000*r^8*v ≤ 8000000*r^12 + v^3 := by
  have p := s.pos
  by_cases k : v ≤ 200*r^4
  · linarith [mul_le_mul_of_nonneg_left k (by positivity : 0 ≤ 40000*r^8),
        pow_nonneg d 3]
  · have h := pow_le_pow_left₀ (by positivity) (not_le.mp k).le 2
    linarith [mul_le_mul_of_nonneg_left h d,show 0 < r^12 by positivity]

theorem Size.cost (s : Size r) (w : n*r^2 ≤ 24) (e q : ℕ → ℝ)
    (dp : 0 ≤ D) (p0 : ∀ i ∈ range n, 0 ≤ e i)
    (p : ∀ i ∈ range n, (e i)^3 ≤ 16*q i)
    (k : r^2*(∑ i ∈ range n, q i) ≤ (r^2+48*(D+r^3))*r^10) :
    (∑ i ∈ range n, e i) ≤ 5000*r^2+D/40 := by
  have h := sum_le_sum (s := range n)
    (fun i hi => (s.trade (e i) (p0 i hi)).trans
      (add_le_add le_rfl (p i hi)))
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,card_range,← mul_sum] at h
  have v := s.pos
  apply le_of_mul_le_mul_left _ (show 0 < 40000*r^10 by positivity)
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg r),k,
    mul_le_mul_of_nonneg_right w (show 0 ≤ r^12 by positivity),
    mul_le_mul_of_nonneg_right s.cube (show 0 ≤ r^10 by positivity),
    mul_nonneg dp (show 0 ≤ r^10 by positivity),show 0 < r^12 by positivity]

theorem Ratio.accumulate (g : Ratio a) (s : Size r) (b : Budget r H)
    (x : ℝ) (w : n*r^2 ≤ 24) (dp : 0 ≤ D)
    (z : ℕ → ℝ) (E : ℕ → ℝ → ℝ) (u : ∀ i, Spike H (E i))
    (p : ∀ i ∈ range n, z i ∈ Set.Icc (0:ℝ) 4)
    (e : ∀ i ∈ range n, |z i-walk a i x| ≤ D) :
    (∑ i ∈ range n, |E i (z i)|) ≤ 5000*r^2+D/40 := by
  have v := s.pos
  have d := g.charges x w z b (by positivity : 0 ≤ r^3)
    (fun i hi => s.box (p i hi)) e dp
  exact s.cost w _ _ dp (fun i _ => abs_nonneg _) (fun i hi =>
    (u i).local_charge s b (p i hi)) d

end ClockFlow.Golden
