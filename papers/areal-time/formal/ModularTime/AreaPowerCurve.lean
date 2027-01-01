import ModularTime.AreaPowerMix
import ModularTime.AreaInstantCurve

/-! The coefficient a is four times the squared harmonic. For a ≤ b,
the difference of the log frequencies is increasing and concave.
This also holds for the prescription retaining only the WKB shear
while leaving the instantaneous frequency unchanged. -/
noncomputable section
namespace ModularTime.Gowdy.Shared
open Real Set Cov
set_option maxHeartbeats 950000

def logRate (a x : ℝ) := (log (a+x) - log a)/2
def contrast (a b x : ℝ) := logRate a x - logRate b x
def sensitivity (a b x : ℝ) := (b-a)/(2*(a+x)*(b+x))
def lastDiff (a b H x : ℝ) := contrast a b H - contrast a b (H-x)

variable {a b H d x y : ℝ}

theorem logRate_eq (ha : 0 < a) (hx : 0 ≤ x) :
    logRate a x = log (√(1+x/a)) := by
  unfold logRate
  rw [Real.log_sqrt (by positivity),show 1+x/a = (a+x)/a by field_simp,
    Real.log_div (by positivity) ha.ne']

theorem contrast_deriv (ha : 0 < a) (hb : 0 < b) (hx : 0 ≤ x) :
    HasDerivAt (contrast a b) (sensitivity a b x) x := by
  have hd (u : ℝ) (hu : 0 < u) : HasDerivAt (logRate u) (1/(u+x)/2) x := by
    exact ((((hasDerivAt_id' x).const_add u).log (by show u+x ≠ 0; positivity)).sub_const
      (log u)).div_const 2
  convert (hd a ha).sub (hd b hb) using 1
  unfold sensitivity
  field_simp
  ring

theorem sensitivity_anti (ha : 0 < a) (hab : a ≤ b) (hx : 0 ≤ x) (hxy : x ≤ y) :
    sensitivity a b y ≤ sensitivity a b x := by
  have hb := ha.trans_le hab
  unfold sensitivity
  apply div_le_div_of_nonneg_left (sub_nonneg.mpr hab) (by positivity)
  have := hx.trans hxy
  gcongr

theorem contrast_mono (ha : 0 < a) (hab : a ≤ b) (hx : 0 ≤ x) (hxy : x ≤ y) :
    contrast a b x ≤ contrast a b y := by
  have hb := ha.trans_le hab
  have hm : MonotoneOn (contrast a b) (Ici (0:ℝ)) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
      (fun t ht => (contrast_deriv ha hb ht).continuousAt.continuousWithinAt)
      (fun t ht => (contrast_deriv ha hb (interior_subset ht)).hasDerivWithinAt)
    intro t ht
    have ht' : 0 ≤ t := interior_subset ht
    exact div_nonneg (sub_nonneg.mpr hab) (by positivity)
  exact hm hx (hx.trans hxy) hxy

theorem end_min (ha : 0 < a) (hab : a ≤ b) (hd : 0 ≤ d) (hx : 0 ≤ x)
    (hh : x+d ≤ H) : lastDiff a b H d ≤ contrast a b (x+d) - contrast a b x := by
  have hb := ha.trans_le hab
  let f (z : ℝ) := contrast a b z - contrast a b (z+d)
  have der (z : ℝ) (hz : 0 ≤ z) :
      HasDerivAt f (sensitivity a b z - sensitivity a b (z+d)*1) z :=
    (contrast_deriv ha hb hz).sub
      ((contrast_deriv ha hb (add_nonneg hz hd)).comp (h:=fun t : ℝ => t+d) z ((hasDerivAt_id' z).add_const d))
  have hm : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
      (fun z hz => (der z hz).continuousAt.continuousWithinAt)
      (fun z hz => (der z (interior_subset hz)).hasDerivWithinAt)
    intro z hz
    have hz' : 0 ≤ z := interior_subset hz
    rw [mul_one]
    exact sub_nonneg.mpr (sensitivity_anti ha hab hz' (by linarith))
  have he := hm (show x ∈ Ici (0:ℝ) from hx) (show H-d ∈ Ici (0:ℝ) from
    (by rw [mem_Ici]; linarith)) (by linarith)
  unfold f at he
  rw [sub_add_cancel] at he
  unfold lastDiff
  linarith only [he]

theorem end_mix {s t : ℝ} (ha : 0 < a) (hab : a ≤ b) (hx : x ∈ Icc 0 H)
    (hy : y ∈ Icc 0 H) (hs : 0 ≤ s) (ht : 0 ≤ t) (hc : s+t ≤ 1) :
    lastDiff a b H (s*x+t*y) ≤ s * lastDiff a b H x + t * lastDiff a b H y := by
  have hd (z : ℝ) (hz : z ∈ Icc 0 H) :
      HasDerivAt (lastDiff a b H) (sensitivity a b (H-z)) z := by
    have h := (contrast_deriv ha (ha.trans_le hab) (sub_nonneg.mpr hz.2)).comp z
      ((hasDerivAt_id' z).const_sub H)
    convert h.const_sub (contrast a b H) using 1
    ring
  apply mix hd _ (by simp [lastDiff]) hx hy hs ht hc
  intro u hu v hv huv
  exact sensitivity_anti ha hab (sub_nonneg.mpr hv.2) (by linarith)

end ModularTime.Gowdy.Shared
