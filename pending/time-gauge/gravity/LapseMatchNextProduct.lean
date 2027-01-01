import LapseMatchNextPolar

/-! # One disjoint commutation test can detect a singular position law -/
noncomputable section
namespace ADM.LapseShell.Dual.Split
open Filter Set Torus TorusSpace Phase Quantum MeasureTheory Finset
open scoped Real Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
set_option maxRecDepth 3500


variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {u : Study R (Torus.State μ F)} {A : Ω → R →ₗ[ℝ] ℝ}
  {l m : R} {d : Cap.Density Ω} {κ : ℝ}

variable {p q r : R} {a C : ℝ}

/-- The centered first reading is in the original domain by linearity. -/
def centered (u : Study R (Torus.State μ F)) (q : R) (a : ℝ) : u.D :=
  ⟨u.F q u.ψ.val,u.keeps q⟩ - (a : ℂ) • u.ψ

/-- The position law makes the product identically zero. Thus no new
assumption on the domain of a product is implicit in the ensuing test. -/
theorem annihilated (h : One.Readout u A)
    (hz : ∀ᵐ z ∂μ, A z p * (A z q - a) = 0) :
    u.F p (centered u q a).val = 0 := by
  apply Lp.ext
  have he : (centered u q a).val = u.F q u.ψ.val - (a : ℂ) • u.ψ.val := rfl
  rw [he]
  filter_upwards [h.action p (u.F q u.ψ.val - (a : ℂ) • u.ψ.val),
    Lp.coeFn_sub (u.F q u.ψ.val) ((a : ℂ) • u.ψ.val),Lp.coeFn_smul (a : ℂ) u.ψ.val,
    h.action q u.ψ.val,hz,Lp.coeFn_zero F 2 μ] with z hp hs ha hq h0 he
  rw [hp,hs,Pi.sub_apply,ha,Pi.smul_apply,hq,← sub_smul,smul_smul,
    ← Complex.ofReal_sub,← Complex.ofReal_mul,h0,Complex.ofReal_zero,zero_smul,he,Pi.zero_apply]

/-- The norm of the offending commutator on the centered input is
the norm of the first velocity after multiplication by the disjoint probe. -/
theorem after (h : One.Readout u A)
    (hz : ∀ᵐ z ∂μ, A z p * (A z q - a) = 0) (l : R) :
    u.F p (u.H l (centered u q a)) = u.F p (u.velocity l q) := by
  apply Lp.ext
  have he : u.H l (centered u q a) = u.hit l q - (a : ℂ) • u.H l u.ψ := by
    rw [centered,map_sub,map_smul,Study.hit]
  rw [he,Study.velocity,Study.base]
  let x := u.hit l q
  let y := u.H l u.ψ
  filter_upwards [h.action p (x - (a : ℂ) • y),h.action p (x - u.F q y),
    Lp.coeFn_sub x ((a : ℂ) • y),Lp.coeFn_sub x (u.F q y),
    Lp.coeFn_smul (a : ℂ) y,h.action q y,hz] with z hp hp' hs hs' ha hq h0
  have h1 := sub_eq_zero.mp (by rw [← mul_sub]; exact h0 : A z p * A z q - A z p * a = 0)
  change u.F p (x - (a : ℂ) • y) z = u.F p (x - u.F q y) z
  rw [hp,hp',hs,hs',Pi.sub_apply,Pi.sub_apply,ha,Pi.smul_apply,hq,smul_sub,smul_sub,
    smul_smul,smul_smul,← Complex.ofReal_mul,← Complex.ofReal_mul,h1]

theorem bounded_pair (h : One.Readout u A) (x : Torus.State μ F) (hc : 0 ≤ C)
    (hr : ∀ᵐ z ∂μ, |A z r| ≤ C * |A z p|) :
    |realPair x (u.F r u.ψ.val)| ≤ C * (‖u.F p x‖ * ‖u.ψ.val‖) := by
  rw [← One.row_move (h.action r u.ψ.val) (h.action r x),← One.row_mean]
  refine abs_integral_le_integral_abs.trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (One.row_bound (u.F p x) u.ψ.val) hc))
  rw [← integral_const_mul]
  refine integral_mono_ae (One.row_int (u.F r x) u.ψ.val).abs
    ((One.row_int (u.F p x) u.ψ.val).abs.const_mul _) ?_
  filter_upwards [h.action r x,h.action p x,hr] with z he he' hb
  have hw (c : ℝ) : realPair ((c : ℂ) • x z) (u.ψ.val z) = c * realPair (x z) (u.ψ.val z) := by
    simp only [realPair,inner_smul_left,Complex.conj_ofReal,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero]
  change |realPair (u.F r x z) (u.ψ.val z)| ≤ C * |realPair (u.F p x z) (u.ψ.val z)|
  rw [he,he',hw,hw,abs_mul,abs_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hb (abs_nonneg _)

/-- A lower bound on the failure of commutation on a single first
reading. No second lapse, bracket, operator square or reality is used. -/
theorem disjoint_cost (h : One.Readout u A) (hs : Rows u l) (hk : Contact u d l κ)
    (hz : ∀ᵐ z ∂μ, A z p * (A z q - a) = 0)
    (hc : 0 ≤ C) (hr : ∀ᵐ z ∂μ, |A z r| ≤ C * |A z p|) :
    |(-3/8) * κ * Cap.exposure d u.ψ.val (l*q*r)| ≤
      C * (‖u.F p (u.H l (centered u q a))‖ * ‖u.ψ.val‖) := by
  rw [after h hz,← polarized h hs hk]
  exact bounded_pair h _ hc hr

theorem disjoint_failure (h : One.Readout u A) (hs : Rows u l) (hk : Contact u d l κ)
    (hz : ∀ᵐ z ∂μ, A z p * (A z q - a) = 0)
    (hc : 0 ≤ C) (hr : ∀ᵐ z ∂μ, |A z r| ≤ C * |A z p|)
    (hn : κ ≠ 0) (he : Cap.exposure d u.ψ.val (l*q*r) ≠ 0) :
    ∃ y : u.D, y.val = u.F p (centered u q a).val ∧
      u.H l y ≠ u.F p (u.H l (centered u q a)) := by
  refine ⟨0,(annihilated h hz).symm,?_⟩
  intro heq
  have hh := disjoint_cost h hs hk hz hc hr
  rw [← heq,map_zero,norm_zero,zero_mul,mul_zero] at hh
  exact (abs_pos.mpr (mul_ne_zero (mul_ne_zero (by norm_num : (-3/8:ℝ) ≠ 0) hn) he)).not_ge hh

#print axioms annihilated
#print axioms after
#print axioms bounded_pair
#print axioms disjoint_cost
#print axioms disjoint_failure

end ADM.LapseShell.Dual.Split
