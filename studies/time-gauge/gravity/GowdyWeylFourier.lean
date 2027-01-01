import GowdyWeylProjective

/-! # Identification of the quarter turn with the unitary Fourier transform

The convergent integral formula is proved on a dense linear domain.
Both signs of the Fourier transform extend to all of L² by unitarity.
-/
noncomputable section
namespace ADM.Gowdy.Weyl
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1150000

open UV

def quarter : Step := ⟨0,1,-1,0⟩

theorem quarter_det : quarter.det = 1 := by norm_num [quarter,Step.det]

def fourier := U quarter quarter_det

theorem fourier_vacuum : fourier vacuum = vacuum := by
  have ha : quarter.alpha = -Complex.I := by apply Complex.ext <;> norm_num [Step.alpha,quarter]
  have hz : ‖vacuum - U quarter quarter_det vacuum‖^2 = 0 := by
    rw [norm_sub_sq (𝕜 := ℂ),vacuum_positive,ha,norm_neg,Complex.norm_I,
      LinearIsometryEquiv.norm_map,vacuum_norm]
    norm_num
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hz))).symm

theorem fourier_W (q p : ℝ) (f : H) :
    fourier (W q p f) = W p (-q) (fourier f) := by
  rw [fourier,covariance]
  simp [Step.top,Step.bot,quarter]

theorem inverse_W (q p : ℝ) (f : H) :
    fourier.symm (W q p f) = W (-p) q (fourier.symm f) := by
  apply fourier.injective
  rw [LinearIsometryEquiv.apply_symm_apply,fourier_W,neg_neg,
    LinearIsometryEquiv.apply_symm_apply]

def integralF (f : H) (t : ℝ) : ℂ :=
  ((Real.sqrt (2*Real.pi))⁻¹:ℝ) * ∫ x : ℝ, phase (-t*x) * f x

private theorem integralF_vacuum (t : ℝ) : integralF vacuum t = shape 1 0 t := by
  have hp : 0 < ((1/2:ℝ):ℂ).re := by norm_num
  have he : (∫ x : ℝ, phase (-t*x) * vacuum x) = (prefactor 1:ℂ) *
      ∫ x : ℝ, Complex.exp (Complex.I * ((-t:ℝ):ℂ) * x) *
        Complex.exp (-((1/2:ℝ):ℂ) * (x:ℂ)^2) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [gaussian_ae 1 0 zero_lt_one] with x hx
    simp only [vacuum,hx,phase,shape,zero_mul,zero_div,Complex.ofReal_zero,add_zero]
    rw [mul_left_comm]
    congr 2 <;> push_cast <;> ring_nf
  rw [integralF,he,fourierIntegral_gaussian hp,← integral_gaussian_complex hp]
  have hs : (∫ x : ℝ, Complex.exp (-((1/2:ℝ):ℂ) * (x:ℂ)^2)) =
      (Real.sqrt (2*Real.pi):ℂ) := by
    rw [show 2*Real.pi = Real.pi/(1/2) by ring,← integral_gaussian,← integral_complex_ofReal]
    simp only [Complex.ofReal_exp,Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_pow]
  rw [hs]
  simp only [shape,zero_mul,zero_div,Complex.ofReal_zero,add_zero]
  have hn : (Real.sqrt (2*Real.pi):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  rw [Complex.ofReal_inv,
    show -((-t:ℝ):ℂ)^2/(4*((1/2:ℝ):ℂ)) = ((-1*t^2/2:ℝ):ℂ) by push_cast; ring]
  field_simp

theorem integralF_W (f : H) (q p t : ℝ) :
    integralF (W q p f) t = phase (-q*(t-p/2)) * integralF f (t-p) := by
  rw [integralF,integralF,mul_left_comm (phase _),← integral_const_mul (phase _),
    ← integral_sub_right_eq_self (fun x => phase (-q*(t-p/2)) * (phase (-(t-p)*x)*f x)) q]
  congr 1
  apply integral_congr_ae
  filter_upwards [W_ae q p f] with x hx
  simp only [hx,action,← mul_assoc,← phase_add]
  rw [show -t*x+p*(x-q/2) = -q*(t-p/2)+ -(t-p)*(x-q) by ring]

private theorem vacuum_int : Integrable (fun x => vacuum x) := by
  have h := ((integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1/2)).ofReal
    (𝕜 := ℂ)).const_mul (prefactor 1:ℂ)
  apply h.congr
  filter_upwards [gaussian_ae 1 0 zero_lt_one] with x hx
  change (prefactor 1:ℂ) * ((Real.exp (-(1/2)*x^2):ℝ):ℂ) = vacuum x
  simp only [vacuum,hx,shape,zero_mul,zero_div,Complex.ofReal_zero,add_zero,Complex.ofReal_exp]
  congr 2
  push_cast
  ring

private theorem orbit_int (q p : ℝ) : Integrable (fun x => W q p vacuum x) := by
  have h := (measurePreserving_sub_right volume q).integrable_comp_of_integrable vacuum_int
  have hc : Continuous (fun x : ℝ => phase (p*(x-q/2))) :=
    phase_cont.comp (continuous_const.mul (continuous_id.sub continuous_const))
  exact (h.bdd_mul hc.aestronglyMeasurable
    ⟨1,fun _ => (phase_norm _).le⟩).congr (W_ae q p vacuum).symm

private theorem forward_orbit (q p : ℝ) :
    ⇑(fourier (W q p vacuum)) =ᵐ[volume] integralF (W q p vacuum) := by
  rw [fourier_W,fourier_vacuum]
  filter_upwards [W_ae p (-q) vacuum,shift_ae p (gaussian_ae 1 0 zero_lt_one)] with x hx hy
  rw [hx,action,integralF_W,integralF_vacuum]
  exact congrArg (_ * ·) hy

private theorem inverse_orbit (q p : ℝ) :
    ⇑(fourier.symm (W q p vacuum)) =ᵐ[volume] fun t => integralF (W q p vacuum) (-t) := by
  have hv : fourier.symm vacuum = vacuum := by
    apply fourier.injective
    rw [LinearIsometryEquiv.apply_symm_apply,fourier_vacuum]
  rw [inverse_W,hv]
  filter_upwards [W_ae (-p) q vacuum,shift_ae (-p) (gaussian_ae 1 0 zero_lt_one)] with x hx hy
  rw [hx,action,integralF_W,integralF_vacuum,show -q*(-x-p/2)=q*(x- -p/2) by ring,
    show -x-p = -(x- -p) by ring]
  simp only [vacuum,hy,shape,neg_sq]

def fourierDomain := Submodule.span ℂ (Set.range (orbit vacuum))

theorem fourier_dense : fourierDomain.topologicalClosure = ⊤ := vacuum_total

private theorem int_mul {f : H} (hf : Integrable (fun x => f x)) (t : ℝ) :
    Integrable (fun x => phase (-t*x) * f x) :=
  hf.bdd_mul (phase_cont.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
    ⟨1,fun _ => (phase_norm _).le⟩

private theorem integralF_add {f g : H} (hf : Integrable (fun x => f x))
    (hg : Integrable (fun x => g x)) (t : ℝ) :
    integralF (f+g) t = integralF f t + integralF g t := by
  rw [integralF,integralF,integralF,← mul_add,← integral_add (int_mul hf t) (int_mul hg t)]
  congr 1
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_add f g] with x hx
  simp only [hx,Pi.add_apply,mul_add]

private theorem integralF_smul (f : H) (c : ℂ) (t : ℝ) :
    integralF (c • f) t = c * integralF f t := by
  rw [integralF,integralF,mul_left_comm c,← integral_const_mul c]
  congr 1
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_smul c f] with x hx
  simp only [hx,Pi.smul_apply,smul_eq_mul]
  ring

private theorem on_span (A : Unitary) (r : ℝ → ℝ)
    (ho : ∀ q p, ⇑(A (W q p vacuum)) =ᵐ[volume] fun t => integralF (W q p vacuum) (r t))
    (f : H) (hf : f ∈ fourierDomain) :
    Integrable (fun x => f x) ∧ ⇑(A f) =ᵐ[volume] fun t => integralF f (r t) := by
  unfold fourierDomain at hf
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨q,p⟩,rfl⟩ := hx
    exact ⟨orbit_int q p,ho q p⟩
  | zero =>
    have he := Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)
    refine ⟨(integrable_zero _ _ _).congr he.symm,?_⟩
    rw [map_zero]
    filter_upwards [he] with t ht
    have hz : (∫ x, phase (-r t*x) * (0:H) x) = 0 := by
      have hh : (fun x => phase (-r t*x) * (0:H) x) =ᵐ[volume] fun _ => (0:ℂ) := by
        filter_upwards [he] with x hx
        simp only [hx,Pi.zero_apply,mul_zero]
      rw [integral_congr_ae hh,integral_zero]
    simp only [ht,Pi.zero_apply,integralF,hz,mul_zero]
  | add x y _ _ hx hy =>
    refine ⟨(hx.1.add hy.1).congr (Lp.coeFn_add x y).symm,?_⟩
    rw [map_add]
    filter_upwards [Lp.coeFn_add (A x) (A y),hx.2,hy.2] with t he ha hb
    simp only [he,Pi.add_apply,ha,hb,integralF_add hx.1 hy.1]
  | smul c x _ hx =>
    refine ⟨(hx.1.smul c).congr (Lp.coeFn_smul c x).symm,?_⟩
    rw [map_smul]
    filter_upwards [Lp.coeFn_smul c (A x),hx.2] with t he ha
    simp only [he,Pi.smul_apply,ha,integralF_smul,smul_eq_mul]

theorem fourier_formula (f : H) (hf : f ∈ fourierDomain) :
    Integrable (fun x => f x) ∧ ⇑(fourier f) =ᵐ[volume] integralF f :=
  on_span fourier id forward_orbit f hf

theorem inverse_formula (f : H) (hf : f ∈ fourierDomain) :
    Integrable (fun x => f x) ∧ ⇑(fourier.symm f) =ᵐ[volume] fun t => integralF f (-t) :=
  on_span fourier.symm Neg.neg inverse_orbit f hf

#print axioms fourier_dense
#print axioms fourier_formula
#print axioms inverse_formula
#print axioms fourier_W
#print axioms inverse_W
#print axioms integralF_W
end ADM.Gowdy.Weyl
