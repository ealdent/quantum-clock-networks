import TorusShearVacCoords

/-! # Removing the coherent normalization in the pure-creation direction -/
noncomputable section
namespace ADM.Quantum.TorusShearVac
open TorusSpace Wheeler Filter
open LatticeCharge (Site)
open TorusModuli (Input Inside Chart Hom)
open TorusQuantum (Width Mode Occ)
open Bargmann
open scoped Topology ContDiff ComplexConjugate
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1200000

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {l : Label ι} {o : Phase ι} {f h : Phase ι → ℂ} {t : ℂ}

variable {v u d e : ℂ}

theorem D_exp (l : Label ι) (hf : DifferentiableAt ℝ f o) :
    Bargmann.D l (fun z => Complex.exp (f z)) o =
      Complex.exp (f o) * Bargmann.D l f o := by
  rw [Bargmann.D,hf.hasFDerivAt.cexp.fderiv]
  simp only [Bargmann.D,ContinuousLinearMap.smul_apply,smul_eq_mul]
  ring

def minusRadius (i : ι) (z : Phase ι) := (-1:ℂ) * (coord i z * conj (coord i z))

def mask (i : ι) (z : Phase ι) := Complex.exp (minusRadius i z)

omit [DecidableEq ι] in
theorem smooth_radius (i : ι) : ContDiff ℝ ∞ (minusRadius i) :=
  contDiff_const.mul ((coord i).contDiff.mul
    (Complex.conjCLE.toContinuousLinearMap.contDiff.comp (coord i).contDiff))

omit [DecidableEq ι] in
theorem smooth_mask (i : ι) : ContDiff ℝ ∞ (mask i) := (smooth_radius i).cexp

theorem mask_step (i : ι) :
    Bargmann.D (i,true) (mask i) = fun z => coord i z * (-mask i z) := by
  funext z
  have hx := (coord i).differentiableAt (x:=z)
  have hy : DifferentiableAt ℝ (fun w => conj (coord i w)) z :=
    Complex.conjCLE.toContinuousLinearMap.differentiableAt.comp z hx
  have hz : Bargmann.D (flip (i,true)) (coord i) z = 1 := by
    rw [Bargmann.D,(coord i).hasFDerivAt.fderiv]
    norm_num [Bargmann.flip]
  unfold mask
  rw [D_exp _ ((smooth_radius i).differentiable (by simp) z)]
  have he : Bargmann.D (i,true) (minusRadius i) z = -coord i z := by
    unfold minusRadius
    have ha : DifferentiableAt ℝ (fun w => coord i w * conj (coord i w)) z := hx.mul hy
    rw [D_const_mul _ _ ha,D_mul _ hx hy,D_conj _ hx,hz,D_coord]
    simp
  rw [he]
  ring

private theorem zero_product (i : ι) (r : ℝ) (hf : Smooth f (origin r)) (n : ℕ) :
    raw (i,true) (origin r) (fun z => coord i z * f z) n = 0 := by
  induction n generalizing f with
  | zero => simp [origin]
  | succ n ih =>
    have he : Bargmann.D (i,true) (fun z => coord i z * f z) =ᶠ[𝓝 (origin r)]
        fun z => coord i z * Bargmann.D (i,true) f z := by
      filter_upwards [hf] with z hz
      rw [D_mul _ (coord i).differentiableAt (hz.differentiableAt (by simp)),D_coord]
      simp
    rw [raw_step,raw,jet_congr_at _ he]
    exact ih (hf.step _)

theorem reads_mask (i : ι) (r : ℝ) (t : ℂ) :
    Reads (i,true) (origin r) t (mask i) 1 0 := by
  have hd : Smooth (fun z => -mask i z) (origin r) :=
    Eventually.of_forall fun _ => (smooth_mask i).contDiffAt.neg
  have hc (n : ℕ) : coef (i,true) (origin r) t (mask i) n = if n = 0 then 1 else 0 := by
    cases n with
    | zero => simp [coef,mask,minusRadius,origin]
    | succ n => rw [coef,raw_step,mask_step,zero_product i r hd n]; simp
  refine ⟨Eventually.of_forall fun _ => (smooth_mask i).contDiffAt,
    (hasSum_ite_eq 0 1).congr_fun hc,?_⟩
  apply hasSum_zero.congr_fun
  intro n
  rw [hc]
  cases n <;> simp

#print axioms mask_step
#print axioms reads_mask

end ADM.Quantum.TorusShearVac
