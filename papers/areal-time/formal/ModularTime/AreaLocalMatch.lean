import ModularTime.AreaLocalTrial

/-! Explicit upper and lower estimates relative to p q s² / M.
The perturbation uses the other mark's probability and a common
multiplier. It suffices that 2s ≤ M g. -/
noncomputable section
namespace ModularTime.Gowdy.LocalClock
open Real Filter Topology
open scoped InnerProductSpace
set_option maxHeartbeats 1400000
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {p q s M g c : ℝ} {x y u v : H}

def factor (s M g : ℝ) := 1+2*(s/(M*g))
def step (s M g : ℝ) := s/M*factor s M g

theorem step_gain (hs : 0 < s) (hm : 0 < M) (hg : 0 < g) (hl : 2*s ≤ M*g) :
    s ≤ step s M g*M - step s M g^2*(M/g)/2 := by
  have hu : factor s M g ≤ 2 := by
    unfold factor
    linarith only [(div_le_iff₀ (show 0 < M*g by positivity)).mpr
      (show s ≤ 1/2*(M*g) by linarith)]
  have hf : 0 < factor s M g := by unfold factor; positivity
  have h1 : step s M g*M = s+2*s^2/(M*g) := by
    unfold step factor;field_simp
  have h2 : step s M g^2*(M/g) = s^2/(M*g)*factor s M g^2 := by
    unfold step;field_simp
  rw [h1,h2,mul_div_assoc 2]
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hf.le hu 2)
    (by positivity : 0 ≤ s^2/(M*g))]

theorem trial_bound (hp : 0 < p) (hq : 0 < q) (ht : p+q=1)
    (hs : 0 < s) (hm : 0 < M) (hg : 0 < g) (hl : 2*s ≤ M*g)
    (hc : 0 ≤ c) (hr : c+s ≤ 1)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hu : ⟪x,u⟫_ℝ = 0) (hv : ⟪y,v⟫_ℝ = 0)
    (h0 : ⟪x,y⟫_ℝ = c)
    (h1 : ⟪x,v⟫_ℝ = M) (h2 : ⟪u,y⟫_ℝ = M)
    (h3 : ‖u‖^2 ≤ M/g) (h4 : ‖v‖^2 ≤ M/g) :
    ∃ a b : ℝ, c+s ≤ ⟪perturb x u a,perturb y v b⟫_ℝ /
      (‖perturb x u a‖*‖perturb y v b‖) ∧
      ratio p q s M (mean p q (a^2*M/‖perturb x u a‖^2)
        (b^2*M/‖perturb y v b‖^2)) ≤ factor s M g^2 := by
  let a := q*step s M g
  let b := p*step s M g
  have hd : 0 < step s M g := by unfold step factor; positivity
  have hab : a+b=step s M g := by
    unfold a b
    rw [← add_mul,add_comm q p,ht,one_mul]
  refine ⟨a,b,perturb_overlap hx hy hu hv h0 h1 h2 h3 h4
    (mul_pos hq hd).le (mul_pos hp hd).le (by positivity) hr ?_,?_⟩
  · rw [hab]
    linarith only [step_gain hs hm hg hl]
  have he : mean p q (a^2*M) (b^2*M) = p*q*step s M g^2*M := by
    unfold mean a b
    linear_combination (p*q*step s M g^2*M)*ht
  have hu' := mul_le_mul_of_nonneg_left (perturb_cost hx hu hm.le a) hp.le
  have hv' := mul_le_mul_of_nonneg_left (perturb_cost hy hv hm.le b) hq.le
  rw [ratio,mean,div_le_iff₀ (by positivity)]
  apply (mul_le_mul_of_nonneg_left (add_le_add hu' hv') hm.le).trans
  rw [← mean,he,step]
  exact le_of_eq (by field_simp)

end ModularTime.Gowdy.LocalClock
