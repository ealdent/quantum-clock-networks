import ModularTime.AreaWindowAverage

/-! Sharp minimax transition on a unit target interval. A shrinkage
toward the midpoint matches two endpoint experiments which interchange
their data laws with probability p up to one half. -/
noncomputable section
namespace ModularTime.Gowdy.Window
open Set Finset
set_option maxHeartbeats 1400000
variable {ι : Type*} [Fintype ι]
variable {p x y z d : ℝ}

def shrink (p z : ℝ) := p+(1-2*p)*z

theorem shrink_point (hp : p ∈ Icc (0:ℝ) (1/2)) (hx : x ∈ Icc (0:ℝ) 1)
    (hz : z ∈ Icc (0:ℝ) 1) :
    (shrink p z-x)^2 ≤ p^2+(1-2*p)*|z-x| := by
  have h1 : 0 ≤ 1-2*p := by linarith only [hp.2]
  have h2 : |z-x| ≤ 1 := abs_le.mpr ⟨by linarith only [hz.1,hx.2],by linarith only [hz.2,hx.1]⟩
  have h3 : |shrink p z-x| ≤ p+(1-2*p)*|z-x| := by
    rw [abs_le,shrink]
    constructor
    · linarith only [mul_le_mul_of_nonneg_left (neg_le_abs (z-x)) h1,
        mul_le_of_le_one_right hp.1 hx.2]
    linarith only [mul_le_mul_of_nonneg_left (le_abs_self (z-x)) h1,mul_nonneg hp.1 hx.1]
  rw [← sq_abs]
  apply (pow_le_pow_left₀ (abs_nonneg _) h3 2).trans
  linarith only [mul_nonneg (mul_nonneg (sq_nonneg (1-2*p)) (abs_nonneg (z-x))) (sub_nonneg.mpr h2)]

theorem shrink_mean {R : ι → Profile y} {v : ι → ℝ}
    (hp : p ∈ Icc (0:ℝ) (1/2)) (hx : x ∈ Icc (0:ℝ) 1)
    (hv : ∀ i, v i ∈ Icc (0:ℝ) 1) (hu : 0 < ∑ i, (R i).p)
    (ha : mean R (fun i => |v i-x|) ≤ p+d) :
    mean R (fun i => (shrink p (v i)-x)^2) ≤ p*(1-p)+(1-2*p)*d := by
  have h1 : 0 ≤ 1-2*p := by linarith only [hp.2]
  rw [mean,div_le_iff₀ hu] at ha ⊢
  calc
    _ ≤ ∑ i, ((p^2+(1-2*p)*|v i-x|)*(R i).p) :=
      sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right
        (shrink_point hp hx (hv i)) (R i).pos.1)
    _ = p^2*(∑ i, (R i).p)+(1-2*p)*(∑ i, |v i-x| *(R i).p) := by
      rw [mul_sum,mul_sum,← sum_add_distrib]
      exact sum_congr rfl (fun i _ => by ring)
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left ha h1]

theorem overlap_lower (p x : ℝ) :
    p*(1-p) ≤ (1-p)*x^2+p*(x-1)^2 := by
  linarith only [sq_nonneg (x-p)]

/-- The decision rule can observe any record, not just a binary
statistic. Both conditional laws are mixtures of common distributions. -/
theorem swapped {a b : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (ha' : ∑ i, a i = 1) (hb' : ∑ i, b i = 1) (f : ι → ℝ) (p : ℝ) :
    2*p*(1-p) ≤
      (∑ i, ((1-p)*a i+p*b i)*(f i)^2) +
      (∑ i, (p*a i+(1-p)*b i)*(f i-1)^2) := by
  have he : 2*p*(1-p) = ∑ i, ((a i+b i)*(p*(1-p))) := by
    rw [← sum_mul,sum_add_distrib,ha',hb']
    ring
  rw [he,← sum_add_distrib]
  refine sum_le_sum ?_
  intro i _
  linarith only [mul_le_mul_of_nonneg_left (overlap_lower p (f i)) (ha i),
    mul_le_mul_of_nonneg_left (overlap_lower p (1-f i)) (hb i)]

/-- With imperfect imitation, restrict each cross pair to its common
mass. The error in the lower bound is relative, even when p is tiny. -/
theorem overlap_mass {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : p ∈ Icc (0:ℝ) 1)
    (x : ℝ) : min a b*(p*(1-p)) ≤ (1-p)*a*x^2+p*b*(x-1)^2 := by
  have h₁ := mul_le_mul_of_nonneg_left (min_le_left a b) (sub_nonneg.mpr hp.2)
  have h₂ := mul_le_mul_of_nonneg_left (min_le_right a b) hp.1
  linarith only [mul_le_mul_of_nonneg_right h₁ (sq_nonneg x),
    mul_le_mul_of_nonneg_right h₂ (sq_nonneg (x-1)),
    mul_le_mul_of_nonneg_left (overlap_lower p x) (le_min ha hb)]

theorem stable {a b r : ℝ} (hr : 0 ≤ r) (ha : a ∈ Icc (0:ℝ) (1/2))
    (hb : b ∈ Icc (0:ℝ) (1/2)) (hc : (1-r)*a ≤ b) (hd : b ≤ (1+r)*a) :
    (1-r)*a*(1-a) ≤ b*(1-b) ∧ b*(1-b) ≤ (1+r)*a*(1-a) := by
  have h1 : 0 ≤ 1-a-b := by linarith only [ha.2,hb.2]
  have h2 := mul_nonneg (mul_nonneg hr ha.1) hb.1
  constructor
  · linarith only [mul_le_mul_of_nonneg_right hc h1,h2]
  linarith only [mul_le_mul_of_nonneg_right hd h1,h2]

end ModularTime.Gowdy.Window
