import ConeData
import ConeCausal

/-! # Global classical wave from the characteristic integral equation -/
noncomputable section
namespace ADM.Cone.KG
open MeasureTheory Set
open scoped Interval
set_option maxHeartbeats 800000

variable {P : Field} {g h : ℝ → ℂ}

theorem series_c2 (v : ℝ) (hp : ContDiff ℝ 1 P) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 1 h) :
    ContDiff ℝ 2 (series P (data v g h)) := by
  have hd := data_c2 v hg hh
  let w := series P (data v g h)
  have hw : Continuous w := series_cont hp.continuous hd.continuous
  have he : w = data v g h - triangle (P*w) :=
    funext (fixed hp.continuous hd.continuous)
  have hw1 : ContDiff ℝ 1 w := by
    rw [he]
    exact (hd.of_le (by norm_num)).sub (triangle_c1 (hp.continuous.mul hw))
  change ContDiff ℝ 2 w
  rw [he]
  exact hd.sub (triangle_c2 (hp.mul hw1))

theorem series_dt (v : ℝ) (hp : ContDiff ℝ 1 P) (hg : ContDiff ℝ 2 g)
    (hh : ContDiff ℝ 1 h) (p : ℝ × ℝ) :
    dt (series P (data v g h)) p =
      dt (data v g h) p - edgeX (P * series P (data v g h)) p := by
  have hd := data_c2 v hg hh
  have hc := hp.continuous.mul (series_cont hp.continuous hd.continuous)
  have he : series P (data v g h) = data v g h - triangle (P*series P (data v g h)) :=
    funext (fixed hp.continuous hd.continuous)
  exact (congrArg (fun f => dt f p) he).trans
    ((has_dt hd p.1 p.2).sub (triangle_dx hc p.1 p.2)).deriv

theorem series_dx (v : ℝ) (hp : ContDiff ℝ 1 P) (hg : ContDiff ℝ 2 g)
    (hh : ContDiff ℝ 1 h) (p : ℝ × ℝ) :
    dx (series P (data v g h)) p =
      dx (data v g h) p - edgeY (P * series P (data v g h)) p := by
  have hd := data_c2 v hg hh
  have hc := hp.continuous.mul (series_cont hp.continuous hd.continuous)
  have he : series P (data v g h) = data v g h - triangle (P*series P (data v g h)) :=
    funext (fixed hp.continuous hd.continuous)
  exact (congrArg (fun f => dx f p) he).trans
    ((has_dx hd p.1 p.2).sub (triangle_dy hc p.1 p.2)).deriv

theorem series_mixed (v : ℝ) (hp : ContDiff ℝ 1 P) (hg : ContDiff ℝ 2 g)
    (hh : ContDiff ℝ 1 h) (p : ℝ × ℝ) :
    dx (dt (series P (data v g h))) p = P p * series P (data v g h) p := by
  have hc := hp.continuous.mul (series_cont hp.continuous (data_c2 v hg hh).continuous)
  have e := ((hasDerivAt_const p.2 (deriv g p.1 / 2 + (1 / (2 * (v : ℂ))) * h p.1)).sub
    (edgeX_dy hc p.1 p.2)).deriv
  simp only [dx, series_dt v hp hg hh, data_dt v hg hh]
  simpa only [zero_sub, neg_neg, Pi.mul_apply] using e

theorem series_diag (v : ℝ) (hp : ContDiff ℝ 1 P) (hg : ContDiff ℝ 2 g)
    (hh : ContDiff ℝ 1 h) (x : ℝ) :
    series P (data v g h) (x,x) = g x := by
  rw [fixed hp.continuous (data_c2 v hg hh).continuous, triangle_diag, sub_zero, data_diag]

theorem series_velocity {v : ℝ} (hv : v ≠ 0) (hp : ContDiff ℝ 1 P)
    (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 1 h) (x : ℝ) :
    (v:ℂ) * (dt (series P (data v g h)) (x,x) - dx (series P (data v g h)) (x,x)) = h x := by
  rw [series_dt v hp hg hh, series_dx v hp hg hh, edgeX_diag, edgeY_diag, sub_zero, sub_zero,
    data_velocity hv hg hh]

theorem series_zero_on (v : ℝ) {a b : ℝ} (hp : Continuous P)
    (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 1 h)
    (hg0 : ∀ t ∈ Icc a b, g t = 0) (hh0 : ∀ t ∈ Icc a b, h t = 0)
    {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    series P (data v g h) (x,y) = 0 :=
  zero_on hp (data_c2 v hg hh).continuous
    (fun _ hr _ hs => data_zero_on v hg0 hh0 hr hs) hx hy

#print axioms series_c2
#print axioms series_dt
#print axioms series_dx
#print axioms series_mixed
#print axioms series_diag
#print axioms series_velocity
#print axioms series_zero_on
end ADM.Cone.KG
