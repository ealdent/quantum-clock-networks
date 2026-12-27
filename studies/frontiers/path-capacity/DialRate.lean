import Frontiers.path_capacity.extensions.DialPhases

/-! Outward rational bounds for the largest eigenvalue and its reciprocal. -/
namespace RemoteTime
open PathClock PathMoments Matrix Finset SignalInfo MeasureTheory Real
open scoped MatrixOrder ComplexOrder
noncomputable section
variable {d : ℕ} {J : Type} [Fintype J] [DecidableEq J]

namespace Example
open PathClock.Dial

def rootGap := √(B^2 + 8*A^2)
def top := 1 + (B+rootGap)/2
def bottom := 1 + (B-rootGap)/2
def rate := 1/top

theorem boxes : 0.5977645175 ≤ A ∧ A ≤ 0.5977645177 ∧
    -0.2391284822 ≤ B ∧ B ≤ -0.2391284819 := by
  obtain ⟨u,v⟩ := cos_box
  have e : cos 2 = 2*(cos 1)^2-1 := by simpa using cos_two_mul 1
  unfold A B
  rw [e]
  exact ⟨by linarith,by linarith,by nlinarith,by nlinarith⟩

theorem limits : 1.70756018 ≤ rootGap ∧ rootGap ≤ 1.70756019 := by
  obtain ⟨a,b,c,d⟩ := boxes
  have u : (0.5977645175:ℝ)^2 ≤ A^2 := by nlinarith
  have v : A^2 ≤ (0.5977645177:ℝ)^2 := by nlinarith
  have s : (0.2391284819:ℝ)^2 ≤ B^2 := by nlinarith
  have t : B^2 ≤ (0.2391284822:ℝ)^2 := by nlinarith
  exact ⟨le_sqrt_of_sq_le (by linarith),sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩⟩

theorem largest : 1 < top ∧ 1 - B ≤ top ∧ bottom ≤ top := by
  obtain ⟨_,_,c,d⟩ := boxes
  unfold top bottom
  exact ⟨by linarith [limits.1],by linarith [limits.1],by linarith [limits.1]⟩

theorem certified : 0.57662948 < rate ∧ rate < 0.57662950 := by
  have p : 0 < top := zero_lt_one.trans largest.1
  rw [rate,lt_div_iff₀ p,div_lt_iff₀ p]
  unfold top
  obtain ⟨_,_,c,d⟩ := boxes
  constructor <;> linarith [limits.1,limits.2]

theorem sum : top + bottom = 2 + B := by unfold top bottom;ring

theorem det : top * bottom = 1 + B - 2*A^2 := by
  have h : rootGap^2 = B^2+8*A^2 := Real.sq_sqrt (by positivity)
  unfold top bottom
  linear_combination -h/4

end Example

end
end RemoteTime
