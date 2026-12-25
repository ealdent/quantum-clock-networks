import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

noncomputable section
open Finset
namespace ObserverBands

variable {I : Type} [Fintype I]

def quad (K : I → I → ℝ) (f : I → ℝ) := ∑ i, ∑ j, K i j*f i*f j

/-- K ij is the real part of the sector compression of H - E.
    Stationarity gives the zero row sums. -/
theorem dirichlet (K : I → I → ℝ) (f : I → ℝ) (sym : ∀ i j, K i j = K j i)
    (stat : ∀ i, ∑ j, K i j = 0) :
    2*quad K f = ∑ i, ∑ j, (-K i j)*(f i - f j)^2 := by
  have l : (∑ i, ∑ j, K i j * (f i)^2) = 0 := by
    simp_rw [← sum_mul, stat, zero_mul, sum_const_zero]
  have r : (∑ i, ∑ j, K i j * (f j)^2) = 0 := by
    rw [sum_comm]
    simp_rw [← sum_mul]
    apply sum_eq_zero
    intro i _
    have h : ∑ j, K j i = 0 := by
      rw [← stat i]
      exact sum_congr rfl fun j _ => sym j i
    rw [h, zero_mul]
  calc
    _ = 2*quad K f - (∑ i, ∑ j, K i j * (f i)^2) -
          (∑ i, ∑ j, K i j * (f j)^2) := by rw [l,r,sub_zero,sub_zero]
    _ = _ := by
      unfold quad
      rw [mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
      refine sum_congr rfl ?_
      intro i _
      rw [mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun j _ => by ring

theorem cut (K : I → I → ℝ) (f : I → ℝ) (sym : ∀ i j, K i j = K j i)
    (stat : ∀ i, ∑ j, K i j = 0) (hole : ∀ i j, K i j = 0 ∨ f i = f j) :
    quad K f = 0 := by
  have z : ∀ i j, (-K i j)*(f i - f j)^2 = 0 := by
    intro i j
    rcases hole i j with h|h <;> simp [h]
  have a := dirichlet K f sym stat
  simp_rw [z, sum_const_zero] at a
  linarith

/-- Any single eigenvector, even away from the spectral edge, splits
    exactly when every coupling across a cut touches
    a zero component on each side. -/
theorem split_stationary (M : I → I → ℝ) (ψ f : I → ℝ) (E : ℝ)
    (stat : ∀ i, ∑ j, M i j * ψ j = E*ψ i)
    (hole : ∀ i j, M i j = 0 ∨ ψ j = 0 ∨ f i = f j) (i : I) :
    ∑ j, M i j * (f j * ψ j) = E*(f i * ψ i) := by
  calc
    _ = ∑ j, f i * (M i j * ψ j) := by
      apply sum_congr rfl
      intro j _
      rcases hole i j with h|h|h <;> rw [h] <;> ring
    _ = _ := by rw [← mul_sum, stat]; ring

theorem endpoint_variance (p q x : ℝ) (hp : 0 < p) (hq : 0 < q) :
    p*q/(p+q) ≤ p*x^2 + q*(1-x)^2 := by
  apply (div_le_iff₀ (by linarith : 0 < p+q)).2
  nlinarith only [sq_nonneg ((p+q)*x-q)]

/-- A low-energy trial function from any ramp f. W counts each
    changing edge twice. The constant d bounds its squared increment. -/
theorem ramp_gap (K W : I → I → ℝ) (f : I → ℝ)
    (sym : ∀ i j, K i j = K j i) (stat : ∀ i, ∑ j, K i j = 0)
    (Δ V p q d B δ : ℝ) (hp : 0 < p) (hq : 0 < q) (hd : 0 ≤ d) (hg : 0 ≤ Δ)
    (ray : Δ * V ≤ quad K f)
    (ends : ∃ x : ℝ, p*x^2 + q*(1-x)^2 ≤ V)
    (locality : ∀ i j, (-K i j)*(f i - f j)^2 ≤ W i j * d)
    (mass : ∑ i, ∑ j, W i j ≤ 2*B*δ) :
    Δ * (p*q/(p+q)) ≤ B*δ*d := by
  obtain ⟨x,hx⟩ := ends
  have lower := mul_le_mul_of_nonneg_left ((endpoint_variance p q x hp hq).trans hx) hg
  have upper : 2 * quad K f ≤ (∑ i, ∑ j, W i j) * d := by
    rw [dirichlet K f sym stat, sum_mul]
    refine sum_le_sum ?_
    intro i _
    rw [sum_mul]
    exact sum_le_sum fun j _ => locality i j
  linarith only [lower,ray,upper,mul_le_mul_of_nonneg_right mass hd]

/-- Each interior bond contributes at most the mean mass of its ends. -/
theorem bond (a b B w : ℝ) (hb : 0 ≤ B) (size : w ≤ B*a*b) :
    2*w ≤ B*(a^2+b^2) := by
  nlinarith only [size,mul_nonneg hb (sq_nonneg (a-b))]

theorem tag_identity (a b c d : ℝ) (left : a^2+b^2=1) (right : c^2+d^2=1) :
    1-(a*c+b*d)=((a-c)^2+(b-d)^2)/2 := by
  linarith

/-- Two real tags retain each diagonal sector and attenuate cross terms.
    K can be the compression of any Hermitian test, no spectral premise. -/
theorem tags (K : I → I → ℝ) (a b : I → ℝ) (unit : ∀ i, (a i)^2+(b i)^2=1) :
    2*((∑ i, ∑ j, K i j) - (quad K a + quad K b)) =
      ∑ i, ∑ j, K i j * ((a i - a j)^2 + (b i - b j)^2) := by
  unfold quad
  rw [← sum_add_distrib, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl ?_
  intro i _
  rw [← sum_add_distrib, ← sum_sub_distrib, mul_sum]
  apply sum_congr rfl
  intro j _
  have t := tag_identity _ _ _ _ (unit i) (unit j)
  nlinarith only [congrArg (fun x => K i j * x) t]

theorem tag_bound (K W : I → I → ℝ) (a b : I → ℝ)
    (unit : ∀ i, (a i)^2+(b i)^2=1) (d B δ : ℝ) (hd : 0 ≤ d)
    (locality : ∀ i j, |K i j * ((a i - a j)^2 + (b i - b j)^2)| ≤ W i j*d)
    (mass : ∑ i, ∑ j, W i j ≤ 2*B*δ) :
    |(∑ i, ∑ j, K i j) - (quad K a + quad K b)| ≤ B*δ*d := by
  let T (i j : I) := K i j * ((a i - a j)^2 + (b i - b j)^2)
  have h : |∑ i, ∑ j, T i j| ≤ (∑ i, ∑ j, W i j) * d := by
    rw [sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
    intro i _
    rw [sum_mul]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => locality i j)
  unfold T at h
  rw [← tags K a b unit,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at h
  linarith only [h, mul_le_mul_of_nonneg_right mass hd]

#print axioms dirichlet
#print axioms cut
#print axioms split_stationary
#print axioms endpoint_variance
#print axioms ramp_gap
#print axioms bond
#print axioms tag_identity
#print axioms tags
#print axioms tag_bound
end ObserverBands
