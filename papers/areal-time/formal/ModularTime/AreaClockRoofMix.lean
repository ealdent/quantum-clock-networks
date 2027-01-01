import ModularTime.AreaClockRoof

/-! An ensemble may have phases. The magnitude of the off-diagonal
entry only bounds the mean of the component magnitudes from below. -/
noncomputable section
namespace ModularTime.Gowdy.ClockRoof
open Real Finset Set
set_option maxHeartbeats 1450000
variable {ι : Type*} {S : Finset ι} {t q : ι → ℝ} {a x k l d : ℝ}

structure Mix (S : Finset ι) (t q : ι → ℝ) (a x : ℝ) : Prop where
  prob : a ∈ Icc (0:ℝ) 1
  pos : 0 ≤ x
  points : ∀ i ∈ S, q i ∈ Icc (0:ℝ) 1
  wt : ∀ i ∈ S, 0 ≤ t i
  mass : ∑ i ∈ S, t i = 1
  mean : ∑ i ∈ S, t i*q i = a
  coh : x ≤ ∑ i ∈ S, t i*off (q i)

def total (S : Finset ι) (t q : ι → ℝ) (k l d : ℝ) :=
  ∑ i ∈ S, t i*price k l d (q i) (off (q i))
def plane (s d x v y : ℝ) := s*v+d*x*y

namespace Mix

theorem line_mean (m : Mix S t q a x) (k l : ℝ) :
    ∑ i ∈ S, t i*line k l (q i) = line k l a := by
  calc
    _ = ∑ i ∈ S, ((k-l)*(t i*q i)+l*t i) := sum_congr rfl fun i _ => by unfold line;ring
    _ = _ := by
      rw [sum_add_distrib,← mul_sum,← mul_sum,m.mean,m.mass,line]
      ring

theorem total_eq (m : Mix S t q a x) (k l d : ℝ) :
    total S t q k l d =
      2*((∑ i ∈ S, t i*radius d (line k l (q i)) (off (q i)))-line k l a) := by
  rw [← m.line_mean k l,← sum_sub_distrib,mul_sum]
  exact sum_congr rfl fun i _ => by unfold price;ring

theorem estimate (m : Mix S t q a x) (hk : 0 < k) (hl : 0 < l) (hd : 0 < d) :
    price k l d a x ≤ total S t q k l d ∧
    (price k l d a x = total S t q k l d →
      ∀ i ∈ S, 0 < t i → line k l a*off (q i) = line k l (q i)*x) := by
  let s := line k l a
  let v := fun i => line k l (q i)
  let A := fun i => t i*plane s d x (v i) (off (q i))
  let B := fun i => t i*(radius d s x*radius d (v i) (off (q i)))
  let Y := ∑ i ∈ S, t i*radius d (v i) (off (q i))
  have hr : 0 < radius d s x := radius_pos hd.le (line_pos hk hl m.prob) x
  have h1 : radius d s x*radius d s x ≤ ∑ i ∈ S, A i := by
    have he : ∑ i ∈ S, A i = s*s+d*x*(∑ i ∈ S, t i*off (q i)) := by
      conv_rhs => lhs;rhs;rw [show s = ∑ i ∈ S, t i*v i from (m.line_mean k l).symm]
      rw [mul_sum,mul_sum,← sum_add_distrib]
      exact sum_congr rfl fun i _ => by dsimp [A,plane];ring
    rw [he,← sq,radius_sq hd.le]
    linarith only [mul_le_mul_of_nonneg_left m.coh (mul_nonneg hd.le m.pos)]
  have h2 : ∀ i ∈ S, A i ≤ B i := fun i hi =>
    mul_le_mul_of_nonneg_left (support hd.le _ _ _ _) (m.wt i hi)
  have h3 : ∑ i ∈ S, B i = radius d s x*Y := by
    unfold Y
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by dsimp [B];ring
  have ht : radius d s x ≤ Y := le_of_mul_le_mul_left
    (h1.trans ((sum_le_sum h2).trans_eq h3)) hr
  rw [m.total_eq,price]
  change 2*(radius d s x-s) ≤ 2*(Y-s) ∧ (2*(radius d s x-s) = 2*(Y-s) → _)
  refine ⟨by linarith only [ht],?_⟩
  intro he i hi hp
  have hy : radius d s x = Y := by linarith only [he]
  rw [← hy] at h3
  have heq := (sum_eq_sum_iff_of_le h2).mp (le_antisymm (sum_le_sum h2)
    (h3.le.trans h1)) i hi
  have ho : 0 ≤ off (q i) := Real.sqrt_nonneg _
  exact (support_iff hd (line_pos hk hl m.prob)
    (line_pos hk hl (m.points i hi)) m.pos ho).mp (mul_left_cancel₀ hp.ne' heq)

end Mix
end ModularTime.Gowdy.ClockRoof
