import ModularTime.AreaArcHeat

/-! An invisible difference kernel on a patch. In a discrete spatial
model, equal kernel values on the observed differences suffice to
annihilate every mean-zero packet. The frequency algebra handles
the position, cross term and momentum simultaneously. -/
noncomputable section
namespace ModularTime.Gowdy.Arc
open Real Finset
set_option maxHeartbeats 1300000

variable {I L : Type*} [Fintype I] [Fintype L]
variable {d k v b p a z c : ℝ}

def power (h C S : I → ℝ) := (∑ i, h i*C i)^2+(∑ i, h i*S i)^2

theorem kernel_identity (h C S : I → ℝ) :
    power h C S = ∑ i, ∑ j, h i*h j*(C i*C j+S i*S j) := by
  unfold power
  rw [sq,sq,sum_mul,sum_mul,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [mul_sum,mul_sum,← sum_add_distrib]
  exact sum_congr rfl (fun _ _ => by ring)

theorem hidden (h : I → ℝ) (C S : L → I → ℝ) (u : L → ℝ)
    (hz : ∑ i, h i = 0)
    (hf : ∀ i j, ∑ k, u k*(C k i*C k j+S k i*S k j) = c) :
    ∑ k, u k * power h (C k) (S k) = 0 := by
  simp_rw [kernel_identity,mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro i _
  rw [sum_comm]
  have he (j : I) :
      ∑ k, u k * (h i*h j*(C k i*C k j+S k i*S k j)) = h i*c*h j := by
    rw [show h i*c*h j = h i*h j*c by ring,← hf i j,mul_sum]
    exact sum_congr rfl (fun _ _ => by ring)
  simp_rw [he]
  rw [← mul_sum,hz,mul_zero]

def cross (p k v b d c : ℝ) := p*(b-v/(2*k))-d*c/2

def raw (p k v b d c : ℝ) : Cov :=
  ⟨p/k,k*(1+cross p k v b d c ^ 2)/p,cross p k v b d c⟩

theorem pure (hp : 0 < p) (hk : 0 < k) (v b d c : ℝ) :
    (raw p k v b d c).ground := by
  exact ⟨by simp only [raw]; positivity,by
    simp only [Cov.det,raw]
    field_simp
    ring⟩

theorem both (hp : 0 < p) (hk : 0 < k) (h : b*c = 0) (v d : ℝ) :
    let x := raw p k v b d c
    let y := raw p k v b (-d) c
    x.P = y.P ∧ x.R-y.R = -d*c ∧ x.Q-y.Q = v*d*c := by
  simp only [raw,cross]
  refine ⟨trivial,by ring,?_⟩
  field_simp
  linarith only [congrArg (fun t => d*k^2*p*t) h]

theorem sign_cancel (hp : 0 < p) (hk : 0 < k) (v b d c : ℝ) :
    (raw p k v b d c).R/p+(v+d)/(2*k) = b + d/2*(1/k-c/p) := by
  simp only [raw,cross]
  field_simp
  ring

theorem covered (hk : 0 < k) (hc : |1/k-c| ≤ z/a) :
    k*(1/k-c)^2 ≤ k*z^2/a^2 := by
  have hh := pow_le_pow_left₀ (abs_nonneg _) hc 2
  rw [sq_abs,div_pow] at hh
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hh hk.le

theorem uncovered (hk : 0 < k) (ha : 0 < a) (hb : a ≤ k)
    (hc : |c| ≤ z*a/k^2) :
    k*(1/k-c)^2 ≤ 1/k + (2*z+z^2)*a/k^2 := by
  have hh := pow_le_pow_left₀ (abs_nonneg _) hc 2
  rw [sq_abs,div_pow] at hh
  have h1 : k*c^2 ≤ z^2*a/k^2 := by
    have h2 := mul_le_mul_of_nonneg_left hh hk.le
    apply h2.trans
    rw [mul_div_assoc',div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ z^2*a*k^3)]
  have h2 : -c ≤ z*a/k^2 := (neg_le_abs _).trans hc
  rw [show k*(1/k-c)^2 = 1/k-2*c+k*c^2 by field_simp; ring]
  rw [show (2*z+z^2)*a/k^2 = 2*(z*a/k^2)+z^2*a/k^2 by ring]
  linarith only [h1,h2]

end ModularTime.Gowdy.Arc
