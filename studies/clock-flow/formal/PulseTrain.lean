import ClockFlow.WaveSpacing

/-! Join the isolated pieces on the full line. No countable
summation of non-smooth series is required. -/
noncomputable section
namespace ClockFlow.Golden.Waves
open Finset
variable {a x y u v h k t : ℝ} {N : ℕ} {i j m n : ℤ}

def Tile (a : ℝ) (N : ℕ) (t x : ℝ) (i m : ℤ) :=
  |i| ≤ (N:ℤ) ∧ |x-site a i m| ≤ N*t

def Active (a : ℝ) (N : ℕ) (t x : ℝ) := ∃ i m, Tile a N t x i m

def train (a : ℝ) (N : ℕ) (t x : ℝ) : ℝ := by
  classical
  exact if h : Active a N t x then
    bump (cut N t h.choose) (x-site a h.choose h.choose_spec.choose) else 0

theorem silent (p : ¬ Active a N t x) : train a N t x = 0 := by
  unfold train
  rw [dif_neg p]

theorem Tile.calc_pulse (h : Tile a N t x i m) (g : Ratio a) (s : Scale N t) :
    train a N t x = bump (cut N t i) (x-site a i m) := by
  have p : Active a N t x := ⟨i,m,h⟩
  have v := p.choose_spec.choose_spec
  have d := (abs_sub_le (site a p.choose p.choose_spec.choose) x (site a i m)).trans
    (add_le_add (by rw [abs_sub_comm]; exact v.2 : |site a p.choose p.choose_spec.choose-x| ≤ N*t) h.2)
  rw [← two_mul] at d
  obtain ⟨e,k⟩ := separate g s h.1 v.1 d
  unfold train
  rw [dif_pos p,← k,← e]

theorem exists_pulse (g : Ratio a) (s : Scale N t) (b : train a N t x ≠ 0) :
    ∃ i m, |i| < (N:ℤ) ∧ Tile a N t x i m := by
  by_cases d : Active a N t x
  · obtain ⟨i,m,h⟩ := d
    refine ⟨i,m,?_,h⟩
    by_contra! k
    exact b ((h.calc_pulse g s).trans (outside ((s.vanish k).trans_le (abs_nonneg _))))
  exact (b (silent d)).elim

theorem Tile.flip (h : Tile a N t x i m) : Tile a N t (-x) (-i) (-m) := by
  unfold Tile
  rw [abs_neg,show -x-site a (-i) (-m) = -(x-site a i m) by unfold site; push_cast; ring,abs_neg]
  exact h

theorem Tile.next (h : Tile a N t x i m) : Tile a N t (x+1) i (m+1) := by
  unfold Tile
  rw [show x+1-site a i (m+1) = x-site a i m by unfold site; push_cast; ring]
  exact h

theorem train_odd (g : Ratio a) (s : Scale N t) (x : ℝ) :
    train a N t (-x) = -train a N t x := by
  by_cases b : Active a N t x
  · obtain ⟨i,m,h⟩ := b
    rw [h.flip.calc_pulse g s,h.calc_pulse g s,
      show -x-site a (-i) (-m) = -(x-site a i m) by unfold site; push_cast; ring,
      show cut N t (-i) = cut N t i by simp [cut],odd]
  have d : ¬Active a N t (-x) := by
    rintro ⟨i,m,h⟩
    exact b ⟨-i,-m,by simpa only [neg_neg] using h.flip⟩
  rw [silent b,silent d,neg_zero]

theorem repeat_train (g : Ratio a) (s : Scale N t) (x : ℝ) :
    train a N t (x+1) = train a N t x := by
  by_cases b : Active a N t x
  · obtain ⟨i,m,h⟩ := b
    rw [h.next.calc_pulse g s,h.calc_pulse g s,
      show x+1-site a i (m+1) = x-site a i m by unfold site; push_cast; ring]
  have d : ¬Active a N t (x+1) := by
    rintro ⟨i,m,h⟩
    apply b
    refine ⟨i,m-1,h.1,?_⟩
    rw [show x-site a i (m-1) = x+1-site a i m by unfold site; push_cast; ring]
    exact h.2
  rw [silent b,silent d]

end ClockFlow.Golden.Waves
