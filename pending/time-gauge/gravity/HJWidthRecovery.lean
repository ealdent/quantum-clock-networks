import HJWidthSigned

/-! # Joint reconstruction of the scale factor and signed parameter

No sign is supplied to the estimators. They use just the measured
complex width and the positive mode frequency. The uniqueness result
allows the two admissible reference roots to differ.
-/
noncomputable section
namespace ADM.Quantum.HJ.Riccati
open Filter Set
open scoped Topology Real
set_option maxHeartbeats 620000

variable {a a' c c' : ℝ} {p p' : ℂ}
variable {ι : Type*} {l : Filter ι} {freq : ι → ℝ} {D D' : ι → ℂ}

def readScale (k : ℝ) (W : ℂ) : ℝ := Real.sqrt (2*(W.im/k))

def readSigned (k : ℝ) (W : ℂ) : ℝ := 8*W.re / (readScale k W)^3

theorem readScale_limit (ha : 0 < a) (hp : p^2 = -1) (hp' : 0 < c*p.im)
    (hf : Tendsto freq l atTop) (hD : Tendsto D l (𝓝 p)) :
    Tendsto (fun j => readScale (freq j) (modeWidth c a (freq j) (D j))) l (𝓝 a) := by
  have h := ((width_leading_im ha hp hp' hf hD).const_mul 2).sqrt
  rw [show 2*(a^2/2) = a^2 by ring, Real.sqrt_sq ha.le] at h
  exact h

theorem readSigned_limit (ha : 0 < a) (hp : p^2 = -1) (hp' : 0 < c*p.im)
    (hf : Tendsto freq l atTop) (hd : ∀ᶠ j in l, 0 < c*(D j).im)
    (hfast : Tendsto (fun j => freq j * reflect p (D j)) l (𝓝 0)) :
    Tendsto (fun j => readSigned (freq j) (modeWidth c a (freq j) (D j))) l (𝓝 c) := by
  have hscale := readScale_limit ha hp hp' hf (data_of_fast hp hp' hf hd hfast)
  have h := ((width_real_limit ha hp hp' hf hd hfast).const_mul 8).div
    (hscale.pow 3) (pow_ne_zero _ ha.ne')
  rw [show 8*(c*a^3/8)/a^3 = c by field_simp] at h
  exact h

theorem joint_limit (ha : 0 < a) (hp : p^2 = -1) (hp' : 0 < c*p.im)
    (hf : Tendsto freq l atTop) (hd : ∀ᶠ j in l, 0 < c*(D j).im)
    (hfast : Tendsto (fun j => freq j * reflect p (D j)) l (𝓝 0)) :
    Tendsto (fun j => (readScale (freq j) (modeWidth c a (freq j) (D j)),
      readSigned (freq j) (modeWidth c a (freq j) (D j)))) l (𝓝 (a,c)) :=
  (readScale_limit ha hp hp' hf (data_of_fast hp hp' hf hd hfast)).prodMk_nhds
    (readSigned_limit ha hp hp' hf hd hfast)

/-- The two families can have different scale factors, expansion signs
and reflected phases a priori. Equal width tails fix both parameters. -/
theorem widths_identify [l.NeBot] (ha : 0 < a) (ha' : 0 < a')
    (hp : p^2 = -1) (hs : 0 < c*p.im) (hp' : p'^2 = -1) (hs' : 0 < c'*p'.im)
    (hf : Tendsto freq l atTop)
    (hd : ∀ᶠ j in l, 0 < c*(D j).im) (hd' : ∀ᶠ j in l, 0 < c'*(D' j).im)
    (hfast : Tendsto (fun j => freq j * reflect p (D j)) l (𝓝 0))
    (hfast' : Tendsto (fun j => freq j * reflect p' (D' j)) l (𝓝 0))
    (he : ∀ᶠ j in l, modeWidth c a (freq j) (D j) = modeWidth c' a' (freq j) (D' j)) :
    a = a' ∧ c = c' := by
  have h := joint_limit ha hp hs hf hd hfast
  have h' := joint_limit ha' hp' hs' hf hd' hfast'
  apply Prod.mk.inj
  refine tendsto_nhds_unique h (h'.congr' ?_)
  filter_upwards [he] with j e
  rw [e]

#print axioms readScale_limit
#print axioms readSigned_limit
#print axioms joint_limit
#print axioms widths_identify
end ADM.Quantum.HJ.Riccati
