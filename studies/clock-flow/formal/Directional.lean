import ClockFlow.Transit

/-! The sharp inequalities use the sum of the two lengths.
A scan refers to one matrix element, without a spatial coordinate. -/
noncomputable section
namespace ClockFlow.Directional
open Real Set Support Waves Interval

structure Scan (l r s : ℝ) (x y : ℕ → ℂ) where
  lpos : 0 ≤ l
  rpos : 0 ≤ r
  positive : 0 < s
  f : ℝ → ℂ
  start : f 0 = 0
  out : ℕ → ℂ
  back : ℕ → ℂ
  forward : 0 < l → Detect (fun t => f (l*t)) out
  reverse : 0 < r → Detect (fun t => f (-r*t)) back
  plus : Trace s (fun t => f (center l r+radius l r*t))
    (fun n => -Complex.I*(x n+(offset s n:ℂ)*Complex.I*y n))
  minus : Trace s (fun t => f (center l r+radius l r*(-t)))
    (fun n => Complex.I*(x n-(offset s n:ℂ)*Complex.I*y n))

variable {l r s a b : ℝ} {x y : ℕ → ℂ} (S : Scan l r s x y)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C : Family E} {u v : E}

def Scan.good :=
  (0 < l → Fast (fun n => ‖S.out n‖)) ∧ (0 < r → Fast (fun n => ‖S.back n‖))

theorem Scan.centered_tests (g : S.good) :
    Fast (fun n => ‖x n‖) ∧ Fast (fun n => sample s n * ‖y n‖) :=
  recentered S.positive (centered S.lpos S.rpos (measured S.start
    (fun h => ⟨S.forward h,g.1 h⟩) (fun h => ⟨S.reverse h,g.2 h⟩))) S.plus S.minus

theorem Scan.even (g : S.good) (R : Resolvent C s u v)
    (e : ∀ n, (y n).re = inner ℝ (R.y n) v) : R.decay := by
  suffices Fast (fun n => sample s n * inner ℝ (R.y n) v) from this
  apply (S.centered_tests g).2.reduce zero_le_one
  intro n
  rw [one_mul,abs_mul,abs_mul,← e]
  exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans (le_abs_self _))
    (abs_nonneg _)

theorem Scan.bound (g : S.good) (R : Resolvent C s u v)
    (e : ∀ n, (y n).re = inner ℝ (R.y n) v) (w : E)
    (left : 0 < a) (right : 0 < b) (unit : ‖w‖ = 1) (ul : ‖u‖^2 = a) (vr : ‖v‖^2 = b)
    (uw : inner ℝ u w = a) (vw : inner ℝ v w = b)
    (base : ∀ t, C.op t w = cosh (s*t) • w) (safe : C.safe (u - a • w)) :
    0 ≤ shortfall s a b :=
  (R.recover (S.even g R e) w S.positive left right unit ul vr uw vw base safe).price

theorem Scan.orthogonal (g : S.good) {p : Pair E s a b} (q : Pair E s a b)
    (same : q.C = p.C) (F : OddFilter p.C s) (sat : shortfall s a b = 0)
    (k : Smoothed s (fun t => inner ℝ (F.J t p.u) q.v) (fun n => (x n).re))
    (t z : ℝ) : inner ℝ (F.J t p.u) (q.past z) = 0 := by
  have h : Fast (fun n => (x n).re) := (S.centered_tests g).1.reduce zero_le_one
    (fun n => by rw [one_mul]; exact (Complex.abs_re_le_norm _).trans (le_abs_self _))
  exact F.perpendicular sat q same k h t z

theorem one_way (t : ℝ) : radius (2*t) 0 = t := by unfold radius; ring

end ClockFlow.Directional
