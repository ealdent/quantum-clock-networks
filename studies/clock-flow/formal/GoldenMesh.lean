import ClockFlow.Golden

/-! A uniform net with explicit work. The conjugate recurrence
keeps the time needed to reach each finer scale under control. -/
noncomputable section
namespace ClockFlow.Golden
open Finset
variable {a x y r : ℝ} {n j : ℕ}

def Reach (a r : ℝ) (n : ℕ) := ∃ m : ℕ, n*a-m*(a+1) = r

theorem Reach.add (b : Reach a x n) (d : Reach a y j) : Reach a (x+y) (n+j) := by
  obtain ⟨k,rfl⟩ := b
  obtain ⟨l,rfl⟩ := d
  exact ⟨k+l,by push_cast; ring⟩

structure Mesh (a r : ℝ) : Prop where
  pos : 0 < r
  block : ∃ k m : ℕ, k*a-m*(a+1) = r ∧ r*(k*a+m) = a^2
  cover : ∀ y, Band a y → ∃ n : ℕ, ∃ u, Reach a u n ∧ n*r ≤ 8 ∧ u ≤ y ∧ y ≤ u+r

theorem Ratio.initial (g : Ratio a) : Mesh a a where
  pos := g.pos
  block := ⟨1,0,by simp,by simp [pow_two]⟩
  cover y p := by
    by_cases z : y ≤ a
    · exact ⟨0,0,⟨0,by simp⟩,by simp,p.1,by simpa using z⟩
    · exact ⟨1,a,⟨0,by simp⟩,by simpa using (show a ≤ 8 by linarith [g.upper]),
        (not_le.mp z).le,by linarith [g.lower,p.2]⟩

theorem Mesh.reduce (h : Mesh a r) (g : Ratio a) : Mesh a (r/(a+1)) := by
  obtain ⟨k,m,p,q⟩ := h.block
  let s := r/(a+1)
  let n := 2*k+m
  let w := k+m
  have l : 0 < a+1 := by linarith [g.pos]
  have sp : 0 < s := div_pos h.pos l
  have tie : s*(a+1) = r := div_mul_cancel₀ r l.ne'
  have e : n*a-w*(a+1) = s := by
    apply mul_right_cancel₀ l.ne'
    rw [tie,← p]
    unfold n w
    push_cast
    linear_combination k*g.sq
  have z : s*(n*a+w) = a^2 := by
    rw [← q,← tie, mul_assoc]
    congr 1
    unfold n w
    push_cast
    linear_combination -(k:ℝ)*g.sq
  have b : (n:ℝ)*s ≤ 2 := by
    have v : (n:ℝ)*s ≤ a := by
      apply le_of_mul_le_mul_right _ g.pos
      nlinarith [mul_nonneg sp.le (Nat.cast_nonneg (α := ℝ) w)]
    exact v.trans g.upper.le
  refine ⟨sp,⟨n,w,e,z⟩,fun y hy => ?_⟩
  obtain ⟨j,u,d,work,left,right⟩ := h.cover y hy
  have t : (j:ℝ)*s ≤ 4 := by
    have v : 2*s ≤ r := by nlinarith [g.lower]
    linarith [mul_le_mul_of_nonneg_left v (Nat.cast_nonneg (α := ℝ) j)]
  have a3 : r ≤ s+s+s := by nlinarith [g.upper]
  have f : Reach a s n := ⟨w,e⟩
  by_cases y1 : y ≤ u+s
  · exact ⟨j,u,d,by linarith,left,y1⟩
  by_cases y2 : y ≤ (u+s)+s
  · exact ⟨j+n,u+s,d.add f,by push_cast; nlinarith,by linarith,y2⟩
  · exact ⟨j+n+n,u+s+s,(d.add f).add f,by push_cast; nlinarith,by linarith,by linarith⟩

end ClockFlow.Golden
