import TorusUncertaintySpectral
import TorusUncertaintyArc

/-! # Quantitative interval overlap for spectral Weyl pairs -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Uncertainty
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace Real ENNReal
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 200000
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {h a b x p : ℝ} (W : Weyl H h)

/-- Closed intervals include the endpoints of all corresponding open windows. -/
def window (x a : ℝ) : Set ℝ := Icc (x-a) (x+a)

theorem measurable_window {x a : ℝ} : MeasurableSet (window x a) := measurableSet_Icc

/-- Both centers may be changed independently. -/
theorem Weyl.missing (hh : h ≠ 0) (ha : 0 ≤ a) (x p : ℝ) (ψ : H)
    {r : ℝ} (hr : 2*a/|h| < r) (k : ℤ) (hk : k ≠ 0) :
    charFun ((W.p.law (W.q.cut (window x a) ψ)).map (· + (-p))) (k*r) = 0 := by
  rw [charFun_map_add_const]
  refine mul_eq_zero_of_left (W.disjoint measurable_window ψ _ ?_) _
  intro y hy hy'
  have hgap := (div_lt_iff₀ (abs_pos.mpr hh)).mp hr
  have hr' : 0 < r := lt_of_le_of_lt (by positivity) hr
  have hk' : 1 ≤ |(k:ℝ)| := by exact_mod_cast Int.one_le_abs hk
  have hlt : 2*a < |-h * (k*r)| := by
    rw [abs_mul,abs_neg,abs_mul,abs_of_pos hr',mul_comm |h|]
    exact hgap.trans_le (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hr'.le hk')
      (abs_nonneg _))
  exact hlt.not_ge (abs_le.mpr ⟨by linarith [hy.2,hy'.1],by linarith [hy.1,hy'.2]⟩)

/-- A position cut yields a momentum probability bounded by the rectangle's
    area in units of 2π|h|. This is an estimate on the unnormalized vector. -/
theorem Weyl.overlap_sq (hh : h ≠ 0) (ha : 0 ≤ a) (hb : 0 ≤ b) (x p : ℝ) (ψ : H) :
    ‖W.p.cut (window p b) (W.q.cut (window x a) ψ)‖^2 ≤
      2*a*b/(π*|h|) * ‖W.q.cut (window x a) ψ‖^2 := by
  let ξ := W.q.cut (window x a) ψ
  have hc : Continuous (fun r : ℝ => r*b/π * ‖ξ‖^2) := by fun_prop
  have hlim := (hc.continuousWithinAt (s:=Ioi (2*a/|h|)) (x:=2*a/|h|)).tendsto
  rw [show 2*a*b/(π*|h|) = 2*a/|h| * b/π by simp only [div_eq_mul_inv,mul_inv_rev]; ring]
  change ‖W.p.cut (window p b) ξ‖^2 ≤ _
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr' : 2*a/|h| < r := hr
  have hz := arc_mass (lt_of_le_of_lt (by positivity) hr').le hb (W.missing hh ha x p ψ hr')
  have e : (fun y : ℝ => y + (-p)) ⁻¹' Icc (-b) b = window p b := by
    ext y
    simp only [mem_preimage,mem_Icc,window]
    constructor <;> rintro ⟨hl,hu⟩ <;> constructor <;> linarith
  rw [map_measureReal_apply (by fun_prop) measurableSet_Icc,e,
    map_measureReal_apply (by fun_prop) MeasurableSet.univ,preimage_univ,
    W.p.total,W.p.mass _ measurable_window] at hz
  exact hz

/-- The Cauchy bound for the two cuts is linear in their geometric mean. -/
theorem Weyl.overlap (hh : h ≠ 0) (ha : 0 ≤ a) (hb : 0 ≤ b) (x p : ℝ) (ψ : H) :
    ‖W.p.cut (window p b) (W.q.cut (window x a) ψ)‖ ≤
      Real.sqrt (2*a*b/(π*|h|)) * ‖W.q.cut (window x a) ψ‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  exact W.overlap_sq hh ha hb x p ψ

#print axioms Weyl.missing
#print axioms Weyl.overlap_sq
#print axioms Weyl.overlap
end ADM.Quantum.TorusAtlas.Uncertainty
