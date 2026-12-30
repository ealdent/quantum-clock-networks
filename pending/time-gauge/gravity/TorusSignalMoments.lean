import TorusSignalPanel
import TorusAntiWickPhysical

/-! # Integrability of every polynomial in finitely many real and imaginary coordinates -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Signal
open Filter MeasureTheory Set
open scoped Topology Real ContDiff BigOperators ComplexConjugate InnerProductSpace ENNReal
set_option synthInstance.maxHeartbeats 245000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1100000

open LatticeCharge (Site)
open Bargmann (mono mono_zero mono_cons)

structure Good (f : Labels → ℝ) : Prop where
  meas : Measurable f
  all : ∀ n : ℕ, Integrable (fun z => |f z|^n) (law AllMode)

namespace Good
variable {f g : Labels → ℝ}

theorem int (h : Good f) : Integrable f (law AllMode) :=
  (h.all 1).mono' h.meas.aestronglyMeasurable (by simp)

theorem const (r : ℝ) : Good (fun _ => r) :=
  ⟨measurable_const,fun _ => integrable_const _⟩

theorem mul (hf : Good f) (hg : Good g) : Good (fun z => f z * g z) := by
  refine ⟨hf.meas.mul hg.meas,fun n => ?_⟩
  refine ((hf.all (n*2)).add (hg.all (n*2))).mono'
    (((hf.meas.mul hg.meas).abs.pow_const n).aestronglyMeasurable) ?_
  filter_upwards with z
  simp only [Real.norm_eq_abs,abs_pow,abs_abs,abs_mul,mul_pow,pow_mul,Pi.add_apply]
  nlinarith [sq_nonneg (|f z|^n - |g z|^n)]

theorem add (hf : Good f) (hg : Good g) : Good (fun z => f z + g z) := by
  refine ⟨hf.meas.add hg.meas,fun n => ?_⟩
  refine (((hf.all n).add (hg.all n)).const_mul ((2:ℝ)^n)).mono'
    (((hf.meas.add hg.meas).abs.pow_const n).aestronglyMeasurable) ?_
  filter_upwards with z
  simp only [Real.norm_eq_abs,abs_pow,abs_abs]
  rcases le_total |f z| |g z| with h|h
  · have hl : |f z + g z| ≤ 2 * |g z| := (abs_add_le _ _).trans (by linarith)
    refine (pow_le_pow_left₀ (abs_nonneg _) hl n).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)
  have hl : |f z + g z| ≤ 2 * |f z| := (abs_add_le _ _).trans (by linarith)
  refine (pow_le_pow_left₀ (abs_nonneg _) hl n).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)

theorem neg (hf : Good f) : Good (fun z => - f z) := by
  simpa only [neg_one_mul] using (const (-1)).mul hf

theorem sub (hf : Good f) (hg : Good g) : Good (fun z => f z - g z) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem pow (hf : Good f) (n : ℕ) : Good (fun z => f z ^ n) :=
  ⟨hf.meas.pow_const n,fun m => by simpa only [pow_mul,abs_pow] using hf.all (n*m)⟩

theorem abs (hf : Good f) : Good (fun z => |f z|) :=
  ⟨hf.meas.abs,fun n => by simpa only [abs_abs] using hf.all n⟩

theorem mono' (hg : Good g) (hf : Measurable f) (h : ∀ z, |f z| ≤ g z) : Good f := by
  refine ⟨hf,fun n => (hg.all n).mono' (hf.abs.pow_const n).aestronglyMeasurable ?_⟩
  filter_upwards with z
  rw [Real.norm_eq_abs,abs_pow,abs_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) ((h z).trans (le_abs_self _)) _

theorem slot (i : AllMode) : Good (fun z => ‖z i‖) := by
  refine ⟨(measurable_pi_apply i).norm,fun n => ?_⟩
  let μ := Multiset.replicate n i
  have hp : 0 < factorials μ := Finset.prod_pos (fun _ _ => by positivity)
  have hc := (coeff_mem μ).integrable (by norm_num)
  have he : (fun z : Labels => |‖z i‖|^n) =
      (fun z : Labels => ‖conj (coeff μ z)‖ * Real.sqrt (factorials μ)) := by
    funext z
    rw [Complex.norm_conj,coeff,norm_div,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (Real.sqrt_pos.mpr hp),div_mul_cancel₀ _ (Real.sqrt_pos.mpr hp).ne',
      abs_of_nonneg (norm_nonneg _),mono]
    simp only [μ,Multiset.map_replicate,Multiset.prod_replicate,norm_pow]
  rw [he]
  exact hc.norm.mul_const _

theorem re (i : AllMode) : Good (fun z => (z i).re) :=
  (slot i).mono' (Complex.measurable_re.comp (measurable_pi_apply i))
    (fun _ => Complex.abs_re_le_norm _)

theorem im (i : AllMode) : Good (fun z => (z i).im) :=
  (slot i).mono' (Complex.measurable_im.comp (measurable_pi_apply i))
    (fun _ => Complex.abs_im_le_norm _)

end Good

/-- The charge-zero pair supplies one diagonal and two conjugate entries. -/
def kernel (j : Site) (z : Labels) :=
  ‖plus j z‖^2 * ‖minus j z‖^2 - 1 - 2 * (plus j z * minus j z).re

def weight (g : Fin 5) (j : Site) (z : Labels) := (shear g z).re * kernel j z

theorem kernel_good (j : Site) : Good (kernel j) := by
  unfold kernel plus minus
  simp only [Complex.mul_re]
  exact (((Good.slot _).pow 2 |>.mul ((Good.slot _).pow 2)).sub (Good.const 1)).sub
    ((Good.const 2).mul (((Good.re _).mul (Good.re _)).sub ((Good.im _).mul (Good.im _))))

theorem weight_good (g : Fin 5) (j : Site) : Good (weight g j) :=
  (Good.re _).mul (kernel_good j)

#print axioms Good.slot
#print axioms weight_good
end ADM.Quantum.AntiWick.Infinite.Signal
