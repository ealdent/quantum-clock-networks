import SliceHarmonicSlope
import SliceHarmonicClockBase

/-! # Quantitative survival on a finite band -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Confidence.Harmonic
open Complex
variable {a b L E C τ : ℝ} {z : ℂ} {F : ℂ → ℂ}
  (hW : ∀ ⦃w : ℂ⦄, 0 ≤ w.re → Regular a b w → (W a b w).re ≤ 1)
  (h0 : ∀ ⦃t : ℝ⦄, |t| < a ∨ b < |t| → (W a b (t*I)).re = 0)

include hW h0

/-- A finite window, with the exact harmonic measure coefficient in
the analytic argument. No assertion of attainability is needed. -/
theorem of_deriv {r : ℝ} (hr : 0 < r) (hw : W a b 0 = 0)
    (hs : HasDerivAt (fun x : ℝ => (W a b x).re) r 0) :
    Estimate a b (1/r) := by
  intro F E C hC hd hb hm ht
  have hE : 0 ≤ E := by
    have h := (hm 1 one_pos).trans (hb (by simp))
    rw [Real.exp_le_one_iff,one_mul] at h
    exact neg_nonpos.mp h
  by_contra! h
  obtain ⟨D,hD,hd'⟩ := exists_between h
  have hp : 0 < D := hC.trans_lt hD
  have hle : D ≤ 1 := hd'.le.trans (Real.exp_le_one_iff.mpr (by
    exact neg_nonpos.mpr (mul_nonneg (by positivity) hE)))
  let L := -Real.log D
  have he : Real.exp (-L) = D := by
    rw [show -L = Real.log D by simp [L],Real.exp_log hp]
  have hl := slope_bound hW h0 hw hs (neg_nonneg.mpr (Real.log_nonpos hp.le hle)) hd hb hm
    (fun t ha hb' => (ht t ha hb').trans (by rw [he]; exact hD.le))
  rw [← he,Real.exp_lt_exp,neg_lt_neg_iff,one_div,inv_mul_eq_div] at hd'
  exact (not_lt_of_ge ((le_div_iff₀ hr).mpr hl)) hd'

#print axioms of_deriv

end Confidence.Harmonic

end ADM.Slice
