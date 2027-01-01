import ClockFlow.TwoViews

/-! Finite absolute error on each raw entropy. The signs of F and G
alone certify future orientation. Magnitudes need the two calibrations. -/
noncomputable section
namespace ClockFlow.Wedge
variable {u v x y r : ℝ}

namespace Views
variable {d m : Views} {ε : ℝ}

structure Noise (d m : Views) (ε : ℝ) : Prop where
  base : |d.base-m.base| ≤ ε
  left : |d.left-m.left| ≤ ε
  right : |d.right-m.right| ≤ ε
  first : |d.first-m.first| ≤ ε
  second : |d.second-m.second| ≤ ε

theorem Noise.bounds (p : Noise d m ε) :
    |d.F-m.F| ≤ 4*ε ∧ |d.G-m.G| ≤ 8*ε ∧ |d.A-m.A| ≤ 6*ε ∧ |d.B-m.B| ≤ 6*ε := by
  have a := abs_le.mp p.base
  have b := abs_le.mp p.left
  have c := abs_le.mp p.right
  have e := abs_le.mp p.first
  have f := abs_le.mp p.second
  simp only [F,G,A,B,abs_le]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith

theorem Noise.future (p : Noise d m ε) (k : d.Fits u v)
    (s : 4*ε ≤ m.F) (t : m.G ≤ -8*ε) : 0 ≤ u ∧ v ≤ 0 := by
  rw [← k.future]
  constructor
  · linarith [(abs_le.mp p.bounds.1).1]
  · linarith [(abs_le.mp p.bounds.2.1).2]

theorem ratio {X Y E δ : ℝ} (f : x = u*y) (a : |x-X| ≤ E) (b : |y-Y| ≤ δ)
    (p : 0 < y) (k : δ < Y) (h : 0 ≤ δ) :
    |u-X/Y| ≤ (E + |X/Y| * δ)/(Y-δ) := by
  rw [le_div_iff₀ (sub_pos.mpr k)]
  have z := (h.trans_lt k).ne'
  apply (mul_le_mul_of_nonneg_left (show Y-δ ≤ y by linarith [(abs_le.mp b).1])
    (abs_nonneg _)).trans
  rw [← abs_of_pos p,← abs_mul,sub_mul,← f,
    show x-X/Y*y = x-X+X/Y*(Y-y) by field_simp; ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_sub_comm Y]
  exact add_le_add a (mul_le_mul_of_nonneg_left b (abs_nonneg _))

theorem Noise.estimate (p : Noise d m ε) (k : d.Fits u v) (a : 6*ε < m.A) (b : 6*ε < m.B) :
    |u-m.plus| ≤ (4*ε+|m.plus| * (6*ε))/(m.A-6*ε) ∧
    |v-m.minus| ≤ (8*ε+|m.minus| * (6*ε))/(m.B-6*ε) := by
  have h := (abs_nonneg _).trans p.base
  obtain ⟨j,t,e,f⟩ := p.bounds
  exact ⟨ratio k.f j e k.a a (by positivity),ratio k.g t f k.b b (by positivity)⟩

end Views
end ClockFlow.Wedge
