import ModularTime.AreaLocal

/-! A uniform differential estimate for the excess over a WKB comparator.
The extra h^(2d) keeps the estimate meaningful right at the vacuum. -/
noncomputable section
namespace ModularTime.Gowdy.WKB
open Real Filter Set
open scoped Topology ContDiff
set_option maxHeartbeats 1200000

variable {h z u a C : ℝ} {d : ℕ} {f : Fn}

theorem cross (m : Moments h) (hz : 0 < z) (hf : 0 < f (h/z)) :
    (shear f (h/z)*m.P z-m.R z)^2 ≤ energy f m z + (energy f m z)^2/4 := by
  let r := f (h/z)
  let b := shear f (h/z)
  let e := energy f m z
  have h₁ : r*m.P z*(e+2) =
      (r*m.P z)^2 + m.P z*m.Q z - 2*b*m.R z*m.P z+b^2*m.P z^2 := by
    unfold e r b
    rw [energy_eq m hf]
    field_simp
    ring
  change (b*m.P z-m.R z)^2 ≤ e+e^2/4
  linarith only [h₁, m.heis z hz, sq_nonneg (2*r*m.P z-(e+2))]

theorem regularized (m : Moments h) (hz : 0 < z) (hf : 0 < f (h/z)) (hh : h ≤ 1)
    (d : ℕ) :
    |h^d*(shear f (h/z)*m.P z-m.R z)| ≤ track f d m z := by
  have he := energy_pos m hz hf
  have ht := track_nonneg m d hz hf
  have hsmall := pow_le_one₀ m.hp.le hh (n:=2*d)
  have hu := mul_le_mul_of_nonneg_left (cross m hz hf) (pow_pos m.hp (2*d)).le
  have hv := mul_le_mul_of_nonneg_right hsmall (sq_nonneg (energy f m z))
  have hw := mul_nonneg (pow_pos m.hp (2*d)).le he
  apply le_of_sq_le_sq _ ht
  rw [sq_abs,mul_pow,← pow_mul,Nat.mul_comm d 2]
  unfold track
  linarith only [hu,hv,hw,sq_nonneg (h^(2*d)),sq_nonneg (energy f m z)]

theorem drift_bound (m : Moments h) (hz : 0 < z) (hh : h ≤ 1)
    (hf : 1/2 ≤ f (h/z)) (hC : 0 ≤ C)
    (hs : |defect f (h/z)| ≤ C*h^(d+2)) :
    ‖drift f m z‖ ≤ 4*C*h*track f d m z := by
  have hp := m.hp
  have h0 : 0 < f (h/z) := by linarith
  have hu := regularized m hz h0 hh d
  rw [abs_mul,abs_of_pos (pow_pos hp _)] at hu
  have ht := track_nonneg m d hz h0
  rw [Real.norm_eq_abs,drift,abs_div,abs_of_pos (mul_pos hp h0),div_le_iff₀ (by positivity),
    abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  calc
    _ ≤ 2*(C*h^(d+2))*|shear f (h/z)*m.P z-m.R z| := by gcongr
    _ = 2*C*h^2*(h^d*|shear f (h/z)*m.P z-m.R z|) := by rw [pow_add];ring
    _ ≤ 2*C*h^2*track f d m z := by gcongr
    _ = 4*C*h*track f d m z*(h*(1/2)) := by ring
    _ ≤ _ := by gcongr

theorem residual (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ u in 𝓝 (0:ℝ), 0 ≤ u →
      |defect (iter (n+1)) u| ≤ C*u^(order n+2) := by
  obtain ⟨a,ha,ha0,he⟩ := adjacent (n+1)
  let c (u : ℝ) := -(a u)*(iter (n+1) u + iter (n+2) u)
  have hc : ContinuousAt c 0 :=
    ha.continuousAt.neg.mul ((iter_good (n+1)).smooth.continuousAt.add
      (iter_good (n+2)).smooth.continuousAt)
  refine ⟨|c 0|+1,by positivity,?_⟩
  filter_upwards [hc.abs.eventually (gt_mem_nhds (by linarith : |c 0| < |c 0|+1)),
    (iter_good (n+1)).step_sq,he] with u h1 h2 h3
  intro hu
  change (iter (n+2) u)^2 = _ at h2
  rw [show order (n+1) = order n+2 by unfold order;omega] at h3
  have hi : defect (iter (n+1)) u = c u*u^(order n+2) := by
    unfold defect c
    rw [← h2]
    linear_combination -(iter (n+1) u + iter (n+2) u)*h3
  rw [hi,abs_mul,abs_of_nonneg (pow_nonneg hu _)]
  exact mul_le_mul_of_nonneg_right h1.le (by positivity)

theorem regular (n : ℕ) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ u ∈ Ioo (0:ℝ) δ,
       1/2 ≤ iter (n+1) u ∧ DifferentiableAt ℝ (iter (n+1)) u ∧
       DifferentiableAt ℝ (J (iter (n+1))) u ∧
       |defect (iter (n+1)) u| ≤ C*u^(order n+2) := by
  obtain ⟨C,hC,hu⟩ := residual n
  have hf := iter_good (n+1)
  have he := ((hf.smooth.continuousAt.eventually (lt_mem_nhds
    (by rw [hf.unit];norm_num : (1:ℝ)/2 < iter (n+1) 0))).and
    (diff_near hf.smooth)).and ((diff_near hf.smooth_J).and hu)
  obtain ⟨δ,hδ,hp⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨C,δ,hC,hδ,fun u h => ?_⟩
  obtain ⟨⟨a,b⟩,c,d⟩ := hp (y:=u) (by rw [Real.dist_eq,sub_zero,abs_of_pos h.1];exact h.2)
  exact ⟨a.le,b,c,d h.1.le⟩

end ModularTime.Gowdy.WKB
