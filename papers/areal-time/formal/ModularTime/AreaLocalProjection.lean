import ModularTime.AreaOrbitLowering

/-!
Overlap of two purifications after projecting a gapped frequency band
onto the respective vacuum. Real parts are represented in the underlying
real Hilbert space. The dual vectors represent the vacuum cross terms
in the energy norm. Their squared radius is the inverse moment H.
-/
noncomputable section
namespace ModularTime.Gowdy.LocalClock
open Real
open scoped InnerProductSpace
set_option maxHeartbeats 1050000

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {p q a b c g M : ℝ} {x y u v : H}

def mean (p q a b : ℝ) := p*a+q*b

theorem weight_sqrt (hp : 0 < p) (hq : 0 < q) (ht : p+q=1) (ha : 0 ≤ a)
    (hb : 0 ≤ b) : √a+√b ≤ √(mean p q a b/(p*q)) := by
  apply Real.le_sqrt (by positivity) (by unfold mean; positivity) |>.mpr
  rw [le_div_iff₀ (by positivity : 0 < p*q)]
  have h : mean p q a b = (p+q)*(p*(√a)^2+q*(√b)^2) := by
    rw [ht,one_mul,Real.sq_sqrt ha,Real.sq_sqrt hb,mean]
  rw [h]
  linarith only [sq_nonneg (p*√a-q*√b)]

theorem weight_product (hp : 0 < p) (hq : 0 < q) (hg : 0 < g)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    √(a/g)*√(b/g) ≤ mean p q a b/(2*√(p*q)*g) := by
  rw [le_div_iff₀ (by positivity : 0 < 2*√(p*q)*g),Real.sqrt_mul hp.le,
    Real.sqrt_div ha,Real.sqrt_div hb]
  have he : mean p q a b = (√p*√a)^2+(√q*√b)^2 := by
    rw [mul_pow,mul_pow,Real.sq_sqrt hp.le,Real.sq_sqrt hq.le,
      Real.sq_sqrt ha,Real.sq_sqrt hb,mean]
  rw [he,show √a/√g*(√b/√g)*(2*(√p*√q)*g) = 2*(√p*√a)*(√q*√b) by
    have hgp := Real.sqrt_pos.mpr hg
    field_simp
    rw [Real.sq_sqrt hg.le]
    ring]
  linarith only [sq_nonneg (√p*√a-√q*√b)]

theorem energy_cross (z w : H) (h : ⟪x,u⟫_ℝ = ⟪z,w⟫_ℝ)
    (hz : ‖z‖^2 ≤ M) (hw : ‖w‖^2 ≤ a) :
    ⟪x,u⟫_ℝ ≤ √M * √a := by
  rw [h]
  exact (real_inner_le_norm z w).trans (mul_le_mul
    ((Real.le_sqrt (norm_nonneg _) ((sq_nonneg _).trans hz)).mpr hz)
    ((Real.le_sqrt (norm_nonneg _) ((sq_nonneg _).trans hw)).mpr hw)
    (norm_nonneg _) (Real.sqrt_nonneg _))

theorem band_overlap (hp : 0 < p) (hq : 0 < q) (ht : p+q=1)
    (hg : 0 < g) (hM : 0 ≤ M) (h : ⟪x,y⟫_ℝ ≤ c)
    (hu : g*‖u‖^2 ≤ a) (hv : g*‖v‖^2 ≤ b)
    (hx : ⟪u,y⟫_ℝ ≤ √M*√a) (hy : ⟪x,v⟫_ℝ ≤ √M*√b) :
    ⟪x+u,y+v⟫_ℝ ≤ c + √(M*mean p q a b/(p*q)) + mean p q a b/(2*√(p*q)*g) := by
  have ha := (mul_nonneg hg.le (sq_nonneg _)).trans hu
  have hb := (mul_nonneg hg.le (sq_nonneg _)).trans hv
  have hu' : ‖u‖ ≤ √(a/g) := (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr
    ((le_div_iff₀ hg).mpr (by rwa [mul_comm]))
  have hv' : ‖v‖ ≤ √(b/g) := (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr
    ((le_div_iff₀ hg).mpr (by rwa [mul_comm]))
  have h0 := (real_inner_le_norm u v).trans
    ((mul_le_mul hu' hv' (norm_nonneg _) (by positivity)).trans (weight_product hp hq hg ha hb))
  have h1 := mul_le_mul_of_nonneg_left (weight_sqrt hp hq ht ha hb) (Real.sqrt_nonneg M)
  rw [inner_add_left,inner_add_right,inner_add_right,
    mul_div_assoc,Real.sqrt_mul hM]
  linarith only [h,hx,hy,h0,h1]

end ModularTime.Gowdy.LocalClock
