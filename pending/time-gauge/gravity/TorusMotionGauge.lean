import TorusMotionGaugeSecant

/-! # A uniform first-difference estimate for the corrected kinetic form

At the base point the corrected momentum and the scalar gradient are small
on the energy scale y. The momentum change and the scalar Hessian have only
the weaker bound on the scale m. No assumption on the corrected momentum
at the moved point is needed. -/
noncomputable section
namespace ADM.Quantum.Motion
open Filter Set
open scoped Topology ContDiff
open TorusSpace Wheeler
open LatticeLift (kin kin_scale_left kin_scale_right kin_add_left kin_add_right
  div_add div_scale pair_rate rate_pair)
open TorusStaticKin (lap hess correction reduce inverse_constant correction_div correction_null
  correction_sym correction_trace correction_pair kin_swap reduce_trace)
open TorusLapse (Cap)
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1400000

variable {z : Q} {B A : Tensor R} {f : R}


variable {z' : Q} {n C δ m y : ℝ}

theorem gauge_reduce_bound (hb : ∀ x, Cap x ((g z).q - delta) (1/256000))
    (B : Tensor R) (f : R) :
    M (reduce (g z).b B f) ≤ M B + 324 * M (hess f) := by
  have hi := gauge_entry (m:=1/64000) (by norm_num) (gauge_inverse hb)
  have ht := gaugeCross_bound hi hi (hess f)
  rw [gaugeCross_self,gaugeAdj,pair_comm (hess f)] at ht
  change M (correction (g z).b f) ≤ _ at ht
  refine (M_add _ _).trans (add_le_add le_rfl ?_)
  rw [M_smul,neg_div,abs_neg,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  linarith only [ht]

theorem gauge_kin_secant (hq : ∀ i j k, chart.d k ((g z).q i j) = 0)
    (hq' : ∀ i j k, chart.d k ((g z').q i j) = 0)
    (hb : ∀ x, Cap x ((g z).q - delta) (1/256000))
    (hb' : ∀ x, Cap x ((g z').q - delta) (1/256000))
    (hd : ∀ x, Cap x ((g z').q - (g z).q) n) (B B' : Tensor R) (f : R) :
    let U := reduce (g z).b B f
    let D := M (B'-B) + 11664*n*M (hess f)
    |avg (kin (g z').q B' B') - avg (kin (g z).q B B)| ≤
      810 * (n * M U^2 + D * (2 * M U + D)) +
        W (divT chart (B'-B)) * W (grad chart f) := by
  intro U D
  let U' := reduce (g z').b B' f
  have hΔ : M (U'-U) ≤ D := gauge_reduce_delta hb hb' hd B B' f
  have h₁ : M U' + M U ≤ 2 * M U + D := by
    have h := M_add (U'-U) U
    rw [sub_add_cancel] at h
    linarith only [h,hΔ]
  exact (gauge_kin_change hq hq' hb hb' hd B B' f).trans
    (add_le_add (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul hΔ h₁ (add_nonneg (M_nonneg _) (M_nonneg _))
        ((M_nonneg _).trans hΔ))) (by norm_num)) le_rfl)

/-- The bound on the increment of the corrected momentum in units of δm. -/
def gaugeDrift (C : ℝ) := C + 11664 * C ^ 2

def gaugePrice (C : ℝ) :=
  810 * (325*C^3 + 2*C*gaugeDrift C + (gaugeDrift C)^2) + C^2

theorem gaugePrice_nonneg (hc : 0 ≤ C) : 0 ≤ gaugePrice C := by
  unfold gaugePrice gaugeDrift
  positivity

private theorem price_bound (hc : 0 ≤ C) (hδ : 0 ≤ δ) (hm : 0 ≤ m) (hy : 0 ≤ y)
    {a b d g : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hg : 0 ≤ g)
    (ham : a ≤ 325*C*m) (hay : a ≤ C*y)
    (hbm : b ≤ gaugeDrift C * δ * m) (hdm : d ≤ C*δ*m) (hgy : g ≤ C*y) :
    810 * (C * δ * a^2 + b * (2*a+b)) + d*g ≤
      gaugePrice C * δ * m * (y + δ * m) := by
  have hk := hb.trans hbm
  have h₁ : C*δ*a^2 ≤ C*δ*((325*C*m)*(C*y)) := by
    rw [sq]
    exact mul_le_mul_of_nonneg_left (mul_le_mul ham hay ha (by positivity)) (by positivity)
  have h₂ := mul_le_mul hbm
    (add_le_add (mul_le_mul_of_nonneg_left hay (by norm_num : (0:ℝ) ≤ 2)) hbm)
    (show 0 ≤ 2*a+b by positivity) hk
  have h₃ := mul_le_mul hdm hgy hg (by positivity)
  refine (add_le_add (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂)
    (by norm_num : (0:ℝ) ≤ 810)) h₃).trans ?_
  let k := gaugeDrift C
  have hk' : 0 ≤ k := by unfold k gaugeDrift; positivity
  have hp : 0 ≤ (810 * (325*C^3+2*C*k) + C^2)*(δ*m)^2 + 810*k^2*δ*m*y := by positivity
  unfold gaugePrice
  unfold k at hp
  linarith only [hp]

/-- In a low-coordinate step of length δ, it suffices to have the sharper y
bound at the initial state. In particular a single approximating potential
can be held fixed over the step, on either side of the base point. -/
theorem gauge_kin_uniform (hq : ∀ i j k, chart.d k ((g z).q i j) = 0)
    (hq' : ∀ i j k, chart.d k ((g z').q i j) = 0)
    (hb : ∀ x, Cap x ((g z).q - delta) (1/256000))
    (hb' : ∀ x, Cap x ((g z').q - delta) (1/256000))
    (hc : 0 ≤ C) (hδ : 0 ≤ δ) (hm : 0 ≤ m) (hy : 0 ≤ y)
    (hd : ∀ x, Cap x ((g z').q - (g z).q) (C*δ))
    {B B' : Tensor R} {f : R}
    (hB : M B ≤ C*m) (hΔ : M (B'-B) ≤ C*δ*m)
    (hV : W (divT chart (B'-B)) ≤ C*δ*m) (hF : M (hess f) ≤ C*m)
    (hU : M (reduce (g z).b B f) ≤ C*y) (hg : W (grad chart f) ≤ C*y) :
    |avg (kin (g z').q B' B') - avg (kin (g z).q B B)| ≤
      gaugePrice C * δ * m * (y + δ * m) := by
  have hδm : M (B'-B) + 11664*(C*δ)*M (hess f) ≤ gaugeDrift C * δ * m := by
    unfold gaugeDrift
    exact (add_le_add hΔ (mul_le_mul_of_nonneg_left hF
      (by positivity : 0 ≤ 11664*(C*δ)))).trans_eq (by ring)
  have hUm : M (reduce (g z).b B f) ≤ 325*C*m := by
    linarith only [gauge_reduce_bound hb B f,hB,hF]
  have hpos := add_nonneg (M_nonneg (B'-B))
    (mul_nonneg (by positivity : 0 ≤ 11664*(C*δ)) (M_nonneg (hess f)))
  exact (gauge_kin_secant hq hq' hb hb' hd B B' f).trans
    (price_bound hc hδ hm hy (M_nonneg _) hpos (W_nonneg _) hUm hU hδm hV hg)

#print axioms gauge_reduce_bound
#print axioms gauge_kin_secant
#print axioms gauge_kin_uniform
end ADM.Quantum.Motion
