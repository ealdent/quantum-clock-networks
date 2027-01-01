import GowdySingleOrbit

/-! # Uniform approximate eigenvectors for finitely many physical tests -/
noncomputable section
namespace ADM.Gowdy.Single
open MeasureTheory Weyl Physical Product Filter UV Operator
open scoped InnerProductSpace ComplexConjugate Topology Interval
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 325000
set_option synthInstance.maxSize 2600
set_option maxRecDepth 3200

open Beam (circumference circumference_pos)

theorem projected_insert {S : Finset ℕ} {r : ℝ} (hr : 1 ≤ r) (z : Point) {i : ℕ}
    (hi : i ∈ S) :
    circumference • P (insertAt S r z i (coherent (axis r))) =
      ‖radial r‖ • output S r z := by
  let L := P.comp (insertAt S r z i)
  have he := L.intervalIntegral_comp_comm (μ := volume) ((orbit_cont r).intervalIntegrable 0 circumference)
  change (∫ θ in (0:ℝ)..circumference, P (insertAt S r z i (orbit r θ))) =
    P (insertAt S r z i (radial r)) at he
  simp only [project_orbit,intervalIntegral.integral_const,sub_zero,insertAt_radial r z hi hr,
    P] at he
  rw [map_smul,Submodule.orthogonalProjection_mem_subspace_eq_self,Complex.coe_smul] at he
  exact he

private theorem avg_estimate {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (L : H₂ →L[ℂ] E) (Y : E) (x r D : ℝ)
    (h : ∀ θ, ‖L (orbit r θ) - micro x θ • Y‖ ≤ D) :
    ‖L (radial r) - (∫ θ in (0:ℝ)..circumference, micro x θ) • Y‖ ≤ D * circumference := by
  have hf : Continuous (fun θ => L (orbit r θ)) := L.continuous.comp (orbit_cont r)
  have hg : Continuous (fun θ => micro x θ • Y) := (micro_cont x).smul (continuous_const (y:=Y))
  have he := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun θ => L (orbit r θ) - micro x θ • Y)
    (a := 0) (b := circumference) (C := D) (fun θ _ => h θ)
  rw [intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _),
    L.intervalIntegral_comp_comm ((orbit_cont r).intervalIntegrable _ _),
    intervalIntegral.integral_smul_const,sub_zero,abs_of_pos circumference_pos] at he
  exact he

theorem averaged_bound {S : Finset ℕ} {r : ℝ} (hr : 1 ≤ r) (z : Point) {i : ℕ}
    (hi : i ∈ S) (a : Pair) (u : ℝ) :
    ‖radial r‖ * ‖meter i a u (output S r z) -
      response (u*r*signal i a z) • output S r z‖ ≤ |u| * gain i a z / 2 * circumference := by
  let L := (window i a u).comp (insertAt S r z i)
  let x := u*r*signal i a z
  let Y := P (insertAt S r z i (coherent (axis r)))
  have h := avg_estimate L Y x r _ (orbit_cos_bound S hr z i a u)
  have hv : (∫ θ in (0:ℝ)..circumference, micro x θ) • Y =
      ‖radial r‖ • (response x • output S r z) := by
    rw [smul_comm,←projected_insert hr z hi,smul_smul,response,div_mul_cancel₀ _ circumference_pos.ne']
  have hw : L (radial r) = ‖radial r‖ • meter i a u (output S r z) := by
    rw [show L (radial r) = window i a u (insertAt S r z i (radial r)) by rfl,
      insertAt_radial r z hi hr,map_smul,Complex.coe_smul]
    rfl
  rw [hv,hw,←smul_sub,norm_smul,Real.norm_of_nonneg (norm_nonneg _)] at h
  exact h

def cost (i : ℕ) (a : Pair) (c : ℝ) (z : Point) :=
  (|c| * gain i a z / 2 * circumference) ^ 2 / floorConst

theorem cost_cont (i : ℕ) (a : Pair) (c : ℝ) : Continuous (cost i a c) :=
  ((((continuous_const.mul (gain_cont i a)).div_const 2).mul continuous_const).pow 2).div_const _

private theorem scale_bound {A B D r : ℝ} (hr : 0 < r) (h : floorConst / r ≤ A^2)
    (hb : 0 ≤ A * B) (ha : A * B ≤ D/r) : B^2 ≤ (D^2 / floorConst) / r := by
  have hh := mul_le_mul_of_nonneg_right h (sq_nonneg B)
  have he := pow_le_pow_left₀ hb ha 2
  rw [mul_pow,div_pow] at he
  have hx := hh.trans he
  have hf := floorConst_pos
  field_simp at hx ⊢
  exact hx

/-- The estimate does not deteriorate when more harmonics are prepared.
No joint readout of noncommuting quadratures has been used. -/
theorem approximate {S : Finset ℕ} {r : ℝ} (hr : 1 ≤ r) (z : Point) {i : ℕ}
    (hi : i ∈ S) (a : Pair) (c : ℝ) :
    ‖meter i a (c/r) (output S r z) - response (c*signal i a z) • output S r z‖ ^ 2 ≤
      cost i a c z / r := by
  have hp := zero_lt_one.trans_le hr
  have h := averaged_bound hr z hi a (c/r)
  rw [div_mul_cancel₀ _ hp.ne',abs_div,abs_of_pos hp] at h
  apply scale_bound hp (radial_floor hr) (by positivity)
  exact h.trans (le_of_eq (by ring))

#print axioms projected_insert
#print axioms approximate

end ADM.Gowdy.Single
