import ClockFlow.PulseSmooth

/-! Bound the *observed* width of each disagreement. The inverse
map may have very large derivative on this short interval. -/
noncomputable section
namespace ClockFlow.Golden.Waves
open Finset
variable {a x y u v h k t : ℝ} {N : ℕ} {i j m n : ℤ}

theorem unscaled (b : |k-h| ≤ t) (p : 0 ≤ x) (q : bump k x ≠ bump h x) :
    |(x+bump h x)-h| ≤ t := by
  rw [pos p,pos p,tent,tent] at q
  rw [abs_le] at b
  rw [pos p,tent,abs_le]
  grind

theorem scaled (s : Scale N t) (p : |x| ≤ N*t) (b : |k-h| ≤ t)
    (v : h ≤ N*t) (q : bump k x ≠ bump h x) :
    |x+slope N*bump h x-h| ≤ 2*t ∨ |x+slope N*bump h x+h| ≤ 2*t := by
  have l : |(x+slope N*bump h x)-(x+bump h x)| ≤ t := by
    rw [show x+slope N*bump h x-(x+bump h x) = -(1/(N:ℝ))*bump h x by
      unfold slope; ring,abs_mul,abs_neg,abs_of_nonneg (by positivity : 0 ≤ 1/(N:ℝ))]
    have z : 0 < (N:ℝ) := by linarith [s.large]
    rw [one_div,inv_mul_le_iff₀ z]
    exact (margin p v).trans (sub_le_self _ (abs_nonneg _))
  rcases le_total 0 x with j | j
  · left
    exact (abs_sub_le _ (x+bump h x) _).trans (by linarith [unscaled b j q])
  · have u := unscaled b (neg_nonneg.mpr j) (by rw [odd,odd]; exact mt neg_inj.mp q)
    rw [odd,← neg_add,sub_eq_add_neg,← neg_add,abs_neg] at u
    rw [abs_le] at l u
    right
    rw [abs_le]
    constructor <;> linarith

theorem Tile.shift (b : Tile a N t x i m) (k : |i+1| ≤ (N:ℤ)) :
    Tile a N t (x+a) (i+1) m := by
  refine ⟨k,?_⟩
  rw [show x+a-site a (i+1) m = x-site a i m by unfold site; push_cast; ring]
  exact b.2

theorem both_tiles (g : Ratio a) (s : Scale N t)
    (r : train a N t (x+a) ≠ train a N t x) :
    ∃ i m, Tile a N t x i m ∧ |i+1| ≤ (N:ℤ) := by
  by_cases b : train a N t x = 0
  · obtain ⟨i,m,p,h⟩ := exists_pulse g s (b ▸ r)
    refine ⟨i-1,m,⟨?_,?_⟩,by rw [sub_add_cancel]; exact p.le⟩
    · rw [abs_lt] at p
      rw [abs_le]
      omega
    · rw [show x-site a (i-1) m = x+a-site a i m by unfold site; push_cast; ring]
      exact h.2
  obtain ⟨i,m,p,h⟩ := exists_pulse g s b
  refine ⟨i,m,h,?_⟩
  rw [abs_lt] at p
  rw [abs_le]
  omega

theorem locate (g : Ratio a) (s : Scale N t)
    (r : clock a N t (x+a)-clock a N t x-a ≠ 0) :
    |clock a N t (x+a)-clock a N t x-a| ≤ t ∧
    ∃ i m, |i| ≤ (N:ℤ) ∧
      (|clock a N t x-(site a i m+cut N t i)| ≤ 2*t ∨
       |clock a N t x-(site a i m-cut N t i)| ≤ 2*t) := by
  have b : train a N t (x+a) ≠ train a N t x := by
    intro e
    apply r
    rw [clock,clock,e]
    ring
  obtain ⟨i,m,p,l⟩ := both_tiles g s b
  have e := (p.shift l).calc_pulse g s
  rw [show x+a-site a (i+1) m = x-site a i m by unfold site; push_cast; ring] at e
  rw [e,p.calc_pulse g s] at b
  constructor
  · unfold clock
    rw [show x+a+slope N*train a N t (x+a)-(x+slope N*train a N t x)-a =
        slope N*(train a N t (x+a)-train a N t x) by ring,abs_mul,abs_of_nonneg s.low,
        e,p.calc_pulse g s]
    exact (mul_le_of_le_one_left (abs_nonneg _) s.thin.le).trans ((edge _ _ _).trans (s.jump i))
  · refine ⟨i,m,p.1,?_⟩
    unfold clock
    rw [p.calc_pulse g s,show x+slope N*bump (cut N t i) (x-site a i m)-(site a i m+cut N t i) =
        x-site a i m+slope N*bump (cut N t i) (x-site a i m)-cut N t i by ring,
      show x+slope N*bump (cut N t i) (x-site a i m)-(site a i m-cut N t i) =
        x-site a i m+slope N*bump (cut N t i) (x-site a i m)+cut N t i by ring]
    exact scaled s p.2 (s.jump i) (s.small i) b

end ClockFlow.Golden.Waves
