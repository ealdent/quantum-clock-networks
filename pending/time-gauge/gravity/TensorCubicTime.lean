import TensorCubicBoundary

/-! # From the regular Euclidean primitive to the first interacting transport equation -/
noncomputable section
namespace ADM.Quantum.HJ.TensorCubic
open Filter Set Flow RadialTT
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

variable (T : Triple) {c : ℝ} {z : ℂ}

theorem denominator_point (c a : ℝ) : denominator T (point c a) ≠ 0 :=
  mul_ne_zero (mul_ne_zero (regular_point _ _ _) (regular_point _ _ _)) (regular_point _ _ _)

def product (T : Triple) (c t : ℝ) := packet T (path c t)

theorem product_ne (c t : ℝ) : product T c t ≠ 0 := by
  rw [product,combined]
  exact mul_ne_zero (denominator_point T c _) (Complex.exp_ne_zero _)

def W (c k t : ℝ) := width c k (datum c) t

def drift (c t : ℝ) :=
  2 * (W c T.x t + W c T.y t + W c T.z t) / (size c t:ℂ)^3

theorem single_rate (hc : c ≠ 0) {k : ℝ} (hk : 0 < k) (t : ℝ) :
    HasDerivAt (X c k) (2*W c k t * X c k t / (size c t:ℂ)^3) t := by
  obtain ⟨hx,e⟩ := ((selected_iff hc hk).mpr rfl).wave hc hk t
  rw [div_eq_iff hx] at e
  rw [W,mul_assoc,← e]
  exact (history hc k).dx t

theorem product_rate (hc : c ≠ 0) (t : ℝ) :
    HasDerivAt (product T c) (drift T c t * product T c t) t := by
  have h := ((single_rate hc T.hx t).mul (single_rate hc T.hy t)).mul
    (single_rate hc T.hz t)
  convert h using 1
  change drift T c t * (X c T.x t * X c T.y t * X c T.z t) = _
  simp only [drift,Pi.mul_apply]
  ring

def weight (T : Triple) (c t : ℝ) := -integral T (path c t) / (hubble c:ℂ)^2

theorem weight_rate (hc : c ≠ 0) (t : ℝ) :
    HasDerivAt (weight T c) (Complex.I * size c t * product T c t) t := by
  have e := (integral_rate T (point_ne hc (size_pos c t))).comp t (path_rate hc t)
  convert e.neg.div_const ((hubble c:ℂ)^2) using 1
  have h := rate_ne hc
  have u := Complex.ofReal_ne_zero.mpr (size_pos c t).ne'
  rw [product,path,point,div_pow,Complex.I_sq]
  field_simp

#print axioms product_rate
#print axioms weight_rate

end ADM.Quantum.HJ.TensorCubic
