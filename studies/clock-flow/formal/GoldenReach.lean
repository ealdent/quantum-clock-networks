import ClockFlow.GoldenMesh

/-! Any target can be approached with at most 24/r steps.
Interior targets can always be approached from a prescribed side. -/
noncomputable section
namespace ClockFlow.Golden
open Finset
variable {a x y r : ℝ} {n j : ℕ}

theorem Ratio.mesh (g : Ratio a) (p : 0 < r) (u : r ≤ 1) :
    ∃ s, Mesh a s ∧ s ≤ r ∧ r ≤ 3*s := by
  have aux (n : ℕ) (v : ℝ) (h : Mesh a v) (c : r ≤ 3*v) (k : 2*v ≤ n*r) :
      ∃ s, Mesh a s ∧ s ≤ r ∧ r ≤ 3*s := by
    induction n generalizing v with
    | zero =>
      rw [Nat.cast_zero,zero_mul] at k
      linarith [h.pos]
    | succ n ih =>
      by_cases j : v ≤ r
      · exact ⟨v,h,j,c⟩
      have t := h.reduce g
      have pos := t.pos
      have e : v/(a+1)*(a+1) = v := div_mul_cancel₀ _ (by linarith [g.pos])
      rw [Nat.cast_succ] at k
      have w : 2*(v/(a+1)) ≤ v := by nlinarith [g.lower]
      exact ih _ t (by nlinarith [g.upper]) (by linarith)
  obtain ⟨n,b⟩ := exists_nat_gt (2*a/r)
  exact aux n _ g.initial (by linarith [g.lower]) ((div_lt_iff₀ p).mp b).le

theorem same_copy {v : ℝ} {d : ℤ} (p : Band a x) (w : 0 < v)
    (b : v < a+1) (e : x = v+d*(a+1)) : x = v := by
  have t : 0 < a+1 := w.trans b
  rcases lt_trichotomy d 0 with k | k | k
  · have u : (d:ℝ) ≤ -1 := by exact_mod_cast (show d ≤ -1 by omega)
    linarith [mul_le_mul_of_nonneg_right u t.le,p.1]
  · simpa [k] using e
  · have u : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
    linarith [mul_le_mul_of_nonneg_right u t.le,p.2]

theorem Ratio.arrive (g : Ratio a) (p : 0 < r) (u : r ≤ 1)
    (h : Band a x) (b : r < y) (c : y < a+1) :
    ∃ n : ℕ, n*r ≤ 24 ∧ y-r ≤ walk a n x ∧ walk a n x ≤ y := by
  obtain ⟨v,t,d,e⟩ := g.mesh p u
  have k : ∃ z : ℤ, Band a (y-x+z*(a+1)) := by
    by_cases w : x ≤ y
    · exact ⟨0,by simp only [Band,Int.cast_zero,zero_mul,add_zero]; constructor <;> linarith [h.1]⟩
    · exact ⟨1,by simp only [Band,Int.cast_one,one_mul]; constructor <;> linarith [h.2]⟩
  obtain ⟨z,w⟩ := k
  obtain ⟨n,q,⟨m,l⟩,j,y1,y2⟩ := t.cover _ w
  obtain ⟨i,_,o⟩ := net_shift a x n
  let b' := x+q-z*(a+1)
  have b1 : y-r ≤ b' := by unfold b'; linarith
  have b2 : b' ≤ y := by unfold b'; linarith
  have eq : walk a n x = b' := by
    apply same_copy (d := z+m-i) (h.stay g _) (by linarith) (by linarith)
    unfold b'
    push_cast
    linarith
  rw [← eq] at b1 b2
  refine ⟨n,?_,b1,b2⟩
  linarith [mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α := ℝ) n)]

theorem Ratio.near (g : Ratio a) (p : 0 < r) (u : r ≤ 1/4)
    (h : Band a x) (d : Band a y) :
    ∃ n : ℕ, n*r ≤ 24 ∧ |walk a n x-y| ≤ 2*r := by
  let z := max (2*r) (min y (a+1-r))
  have lo : r < z := lt_of_lt_of_le (by linarith : r < 2*r) (le_max_left _ _)
  have hi : z < a+1 := max_lt (by linarith [g.lower]) (lt_of_le_of_lt (min_le_right _ _) (by linarith))
  obtain ⟨n,k,b,c⟩ := g.arrive p (by linarith) h lo hi
  refine ⟨n,k,abs_le.mpr ?_⟩
  unfold z at b c
  rcases d with ⟨d₁,d₂⟩
  constructor <;> grind

end ClockFlow.Golden
