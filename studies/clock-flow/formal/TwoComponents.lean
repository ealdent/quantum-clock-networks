import ClockFlow.OddFilter

/-! No specified position observable. Equality and the odd detuning
test make every odd response orthogonal to every reconstructed prefix. -/
noncomputable section
namespace ClockFlow.Waves.OddFilter
open Real Module Interval Support
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {s a b : ℝ}

theorem extend {f : ℝ → ℝ} (neg : ∀ x, f (-x) = -f x)
    (mirror : ∀ x : ℝ, f (2-x)+f x = 2*f 1) (h : ∀ x ∈ Set.Icc (0:ℝ) 1, f x = 0)
    (t : ℝ) : f t = 0 := by
  have grow (n : ℕ) : ∀ x : ℝ, |x| ≤ n → f x = 0 := by
    induction n with
    | zero =>
      intro x hx
      rw [Nat.cast_zero,abs_nonpos_iff] at hx
      exact h x (by simp [hx])
    | succ n ih =>
      have right (x : ℝ) (l : 0 ≤ x) (r : x ≤ (n+1:ℕ)) : f x = 0 := by
        rcases le_total x 1 with k|k
        · exact h x ⟨l,k⟩
        by_cases y : x = 1
        · exact h x ⟨l,y.le⟩
        have i : (1:ℝ) ≤ n := by
          cases n with
          | zero => simp at r; exact (y (le_antisymm r k)).elim
          | succ n => simp
        rw [Nat.cast_succ] at r
        have a := ih (2-x) (abs_le.mpr (by constructor <;> linarith))
        linarith [mirror x,h 1 ⟨zero_le_one,le_rfl⟩]
      intro x hx
      rcases le_total 0 x with w|w
      · exact right x w ((le_abs_self x).trans hx)
      have e := right (-x) (neg_nonneg.mpr w) ((neg_le_abs x).trans hx)
      rwa [neg,neg_eq_zero] at e
  obtain ⟨n,hx⟩ := exists_nat_gt |t|
  exact grow n t hx.le

variable {p : Pair E s a b} (F : OddFilter p.C s)
    (sat : shortfall s a b = 0) {r : ℕ → ℝ}
    (q : Pair E s a b) (same : q.C = p.C)
    (k : Smoothed s (fun t => inner ℝ (F.J t p.u) q.v) r) (h : Fast r)

include sat k h in
theorem all_cross (t : ℝ) : inner ℝ (F.J t p.u) q.v = 0 := by
  apply extend (f := fun t => inner ℝ (F.J t p.u) q.v) _ (F.reflected sat q.v) (k.vanish h)
  intro x
  simp only [F.neg,inner_neg_left]

include sat same k h in
theorem no_return (t : ℝ) : inner ℝ (F.J t p.u) q.u = 0 := by
  have cross := F.all_cross sat q k h
  have v := q.raw sat 0
  rw [same,p.C.zero,sub_zero] at v
  have b' := congrArg (fun u => inner ℝ (F.J t p.u) u) v
  simp only [inner_add_right,real_inner_smul_right] at b'
  have g := q.base
  rw [same] at g
  rw [F.kills q.w g,← p.C.symm] at b'
  have l := congrArg (fun u => inner ℝ u q.v) (F.add t 1 p.u)
  simp only [inner_add_left,real_inner_smul_left,cross] at l
  exact (mul_eq_zero.mp (show cosh s * inner ℝ (F.J t p.u) q.u = 0 by
    rw [show inner ℝ (p.C.op 1 (F.J t p.u)) q.v = 0 by linarith] at b'
    simpa using b')).resolve_left (cosh_pos s).ne'

include sat same k h in
theorem perpendicular (t x : ℝ) : inner ℝ (F.J t p.u) (q.past x) = 0 := by
  rw [Pair.past,same,real_inner_smul_right,← p.C.symm]
  have l := congrArg (fun u => inner ℝ u q.u) (F.add t x p.u)
  simp only [inner_add_left,real_inner_smul_left,F.no_return sat q same k h] at l
  rw [show inner ℝ (p.C.op x (F.J t p.u)) q.u = 0 by linarith,mul_zero]

end ClockFlow.Waves.OddFilter
