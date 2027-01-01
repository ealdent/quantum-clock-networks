import DeSitterFlowPlane
import HJClock
import HJCoMoving

/-! # De Sitter frames on the actual homogeneous volume branch

Write H = hubble c, a = size c t. In a free oscillator plane (C,D)
rotating by kη, the physical data are
x = (C - uD)/a and p = akD/2 with u = Ha/k.
A momentum correction of fraction d gives (y,2r/k) = (C-uD,D+duy).
The corrected choice is d = 1. All oscillator planes use the same
normalization at both ends of a transfer. -/
noncomputable section
namespace ADM.Quantum.HJ.Flow.DeSitter
open ADM.Gowdy.UV (Step)
open Real Filter
open scoped Topology
set_option maxHeartbeats 920000
set_option synthInstance.maxHeartbeats 220000

def eta (c t : ℝ) := if hubble c = 0 then t else -1 / (hubble c * size c t)

def u (c k t : ℝ) := hubble c * size c t / k

def shear (d v : ℝ) : Step := ⟨1,-v,d*v,1-d*v^2⟩

def physical (a v : ℝ) : Step := ⟨1/a,-v/a,0,a⟩

def frame (d c k t : ℝ) := comp (shear d (u c k t)) (rot (k*eta c t))

def original (c k t : ℝ) := comp (physical (size c t) (u c k t)) (rot (k*eta c t))

def transform (d c k s t : ℝ) := transfer (frame d c k s) (frame d c k t)

abbrev corrected := transform 1
abbrev plain := transform 0

def raw (c k s t : ℝ) := transfer (original c k s) (original c k t)

theorem shear_det (d v : ℝ) : (shear d v).det = 1 := by
  simp only [shear,Step.det]
  ring

theorem physical_det {a : ℝ} (ha : 0 < a) (v : ℝ) : (physical a v).det = 1 := by
  simp only [physical,Step.det]
  field_simp
  ring

theorem frame_det (d c k t : ℝ) : (frame d c k t).det = 1 := by
  rw [frame,comp_det,shear_det,rot_det,one_mul]

theorem original_det (c k t : ℝ) : (original c k t).det = 1 := by
  rw [original,comp_det,physical_det (size_pos c t),rot_det,one_mul]

theorem transform_det (d c k s t : ℝ) : (transform d c k s t).det = 1 :=
  transfer_det (frame_det _ _ _ _) (frame_det _ _ _ _)

theorem raw_det (c k s t : ℝ) : (raw c k s t).det = 1 :=
  transfer_det (original_det _ _ _) (original_det _ _ _)

theorem transform_self (d c k s : ℝ) : transform d c k s s = ident :=
  transfer_self (frame_det _ _ _ _)

theorem raw_self (c k s : ℝ) : raw c k s s = ident :=
  transfer_self (original_det _ _ _)

theorem transform_comp (d c k s t w : ℝ) :
    comp (transform d c k t w) (transform d c k s t) = transform d c k s w :=
  transfer_comp _ _ _ (frame_det d c k t)

theorem raw_comp (c k s t w : ℝ) :
    comp (raw c k t w) (raw c k s t) = raw c k s w :=
  transfer_comp _ _ _ (original_det c k t)

theorem transform_reverse (d c k s t : ℝ) :
    transform d c k t s = (transform d c k s t).adj := by
  rw [transform,transform,transfer,transfer,comp_adj]
  simp [Step.adj]

theorem raw_reverse (c k s t : ℝ) : raw c k t s = (raw c k s t).adj := by
  rw [raw,raw,transfer,transfer,comp_adj]
  simp [Step.adj]

theorem eta_deriv (c t : ℝ) : HasDerivAt (eta c) (1 / size c t) t := by
  unfold eta
  by_cases h : hubble c = 0
  · simpa [size,h] using (hasDerivAt_id' t)
  simp only [if_neg h]
  convert (hasDerivAt_const t (-1:ℝ)).div ((size_deriv c t).const_mul (hubble c))
    (mul_ne_zero h (size_pos c t).ne') using 1
  have ht := size_pos c t
  field_simp
  ring

theorem u_deriv (c k t : ℝ) : HasDerivAt (u c k) (hubble c * u c k t) t := by
  convert ((size_deriv c t).const_mul (hubble c)).div_const k using 1
  unfold u
  ring

theorem shear_top (d v x r : ℝ) : (shear d v).top x r = x-v*r := by
  simp [shear,Step.top,sub_eq_add_neg]

theorem shear_bot (d v x r : ℝ) : (shear d v).bot x r = r+d*v*(x-v*r) := by
  simp only [shear,Step.bot]
  ring

theorem physical_top (a v x r : ℝ) : (physical a v).top x r = (x-v*r)/a := by
  simp only [physical,Step.top,div_eq_mul_inv]
  ring

theorem physical_bot (a v x r : ℝ) : (physical a v).bot x r = a*r := by
  simp [physical,Step.bot]

theorem rates_separate {c s t : ℝ} (hc : c ≠ 0) (hd : s ≠ t) :
    size c s ≠ size c t := by
  have h : hubble c ≠ 0 := div_ne_zero (neg_ne_zero.mpr hc) (by norm_num)
  exact fun e => hd (mul_left_cancel₀ h (Real.exp_injective e))

#print axioms eta_deriv
#print axioms u_deriv
#print axioms rates_separate
#print axioms transform_det
#print axioms raw_det
#print axioms transform_comp
#print axioms raw_comp

end ADM.Quantum.HJ.Flow.DeSitter
