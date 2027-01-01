import TorusGravitonCentralSignals

/-! # Normalized superpositions and the corresponding classical mixtures -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair.Central
open LatticeCharge (Site)
open AntiWick.Infinite (End neutral Space AllMode AllOcc)
open Sample (Hilbert)
open Filter
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {S T : Finset Site} {A B : End} {i : Site} {m n : ℕ}


open Sample (ev ev_eq)
variable {ι : Type} {l : Filter ι} {x y : ι → Hilbert}
  {p q : ι → ℂ} {r : ℝ}

/-- The zero sum is assigned zero. The results below prove that the actual
sum is eventually nonzero and this vector has norm one. -/
def superpose (x y : Hilbert) : Hilbert :=
  ((‖x+y‖⁻¹:ℝ):ℂ) • (x+y)

theorem superpose_unit {x y : Hilbert} (h : 0 < ‖x+y‖^2) : ‖superpose x y‖ = 1 := by
  have he : ‖x+y‖ ≠ 0 := by intro hh; simp [hh] at h
  rw [superpose,norm_smul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (by positivity),inv_mul_cancel₀ he]

theorem superpose_eval (x y : Hilbert) (A : End) :
    ev (superpose x y) A =
      (ev x A + ev y A + ((⟪x,A y⟫_ℂ).re + (⟪y,A x⟫_ℂ).re)) / ‖x+y‖^2 := by
  rw [superpose,ev_eq,map_smul,inner_smul_left,Complex.conj_ofReal,inner_smul_right,
    map_add,inner_add_left,inner_add_right,inner_add_right,Complex.re_ofReal_mul,
    Complex.re_ofReal_mul,ev_eq,ev_eq]
  simp only [Complex.add_re]
  ring

theorem scale_eval (c : ℂ) (x : Hilbert) (A : End) :
    ev (c • x) A = ‖c‖^2 * ev x A := by
  rw [ev_eq,map_smul,inner_smul_left,inner_smul_right,← mul_assoc,mul_comm (conj c),
    Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.re_ofReal_mul,ev_eq]

theorem Incoherent.scaled (h : Incoherent l x y)
    (hpq : ∀ᶠ j in l, ‖p j‖^2 + ‖q j‖^2 = 1) :
    Incoherent l (fun j => p j • x j) (fun j => q j • y j) := by
  intro A ha
  have hv : Tendsto (fun j => ⟪x j,A (y j)⟫_ℂ * (conj (p j) * q j)) l (𝓝 0) := by
    apply (h A ha).zero_mul_isBoundedUnder_le
    apply isBoundedUnder_of_eventually_le (a:=(1:ℝ))
    filter_upwards [hpq] with j hj
    simp only [Function.comp_apply,norm_mul,Complex.norm_conj]
    nlinarith only [hj,sq_nonneg (‖p j‖ - ‖q j‖)]
  refine hv.congr' (Eventually.of_forall fun j => ?_)
  dsimp only
  rw [map_smul,inner_smul_left,inner_smul_right]
  ring

theorem Incoherent.sum_sq (h : Incoherent l x y)
    (hr : ∀ᶠ j in l, ‖x j‖^2 + ‖y j‖^2 = r) :
    Tendsto (fun j => ‖x j + y j‖^2) l (𝓝 r) := by
  have hv : Tendsto (fun j => r + 2 * (⟪x j,y j⟫_ℂ).re) l (𝓝 r) := by
    simpa only [Complex.zero_re,mul_zero,add_zero] using
      (((Complex.continuous_re.tendsto _).comp h.overlap).const_mul 2).const_add r
  refine hv.congr' ?_
  filter_upwards [hr] with j hj
  have e := norm_add_sq (𝕜:=ℂ) (x j) (y j)
  change _ = ‖x j‖^2 + 2 * (⟪x j,y j⟫_ℂ).re + ‖y j‖^2 at e
  rw [e]
  linarith only [hj]

theorem Incoherent.superpose_unit (h : Incoherent l x y) (hr : 0 < r)
    (he : ∀ᶠ j in l, ‖x j‖^2 + ‖y j‖^2 = r) :
    ∀ᶠ j in l, ‖superpose (x j) (y j)‖ = 1 :=
  ((h.sum_sq he).eventually (lt_mem_nhds hr)).mono fun _ hi => Central.superpose_unit hi

private theorem ev_le (x : Hilbert) (A : End) : |ev x A| ≤ ‖A‖ * ‖x‖^2 := by
  rw [ev_eq]
  exact (Complex.abs_re_le_norm _).trans ((matrix_bound A x x).trans_eq (by ring))

/-- The diagonal expectations need not have individual limits. -/
theorem Incoherent.mixture (h : Incoherent l x y) (hr : 0 < r)
    (he : ∀ᶠ j in l, ‖x j‖^2 + ‖y j‖^2 = r) (ha : QuasiLocal A) :
    Tendsto (fun j => ev (superpose (x j) (y j)) A - (ev (x j) A + ev (y j) A)/r)
      l (𝓝 0) := by
  have hoff : Tendsto (fun j => (⟪x j,A (y j)⟫_ℂ).re + (⟪y j,A (x j)⟫_ℂ).re) l (𝓝 0) := by
    simpa only [Function.comp_def,Complex.zero_re,add_zero] using
      ((Complex.continuous_re.tendsto _).comp (h A ha)).add
        ((Complex.continuous_re.tendsto _).comp (h.symm A ha))
  have hinv : Tendsto (fun j => (‖x j + y j‖^2)⁻¹ - r⁻¹) l (𝓝 0) := by
    simpa only [sub_self] using ((h.sum_sq he).inv₀ hr.ne').sub_const r⁻¹
  have hv : Tendsto (fun j => ((‖x j + y j‖^2)⁻¹ - r⁻¹) * (ev (x j) A + ev (y j) A))
      l (𝓝 0) := by
    apply hinv.zero_mul_isBoundedUnder_le
    apply isBoundedUnder_of_eventually_le (a:=‖A‖ * r)
    filter_upwards [he] with j hj
    rw [Function.comp_apply,Real.norm_eq_abs,← hj,mul_add]
    exact (abs_add_le _ _).trans (add_le_add (ev_le _ _) (ev_le _ _))
  have hb := hv.add (hoff.div (h.sum_sq he) hr.ne')
  rw [zero_div,add_zero] at hb
  refine hb.congr' (Eventually.of_forall fun j => ?_)
  simp only [superpose_eval,Pi.div_apply]
  ring

theorem Incoherent.equal_mixture (h : Incoherent l x y)
    (hx : ∀ᶠ j in l, ‖x j‖ = 1) (hy : ∀ᶠ j in l, ‖y j‖ = 1) (ha : QuasiLocal A) :
    Tendsto (fun j => ev (superpose (x j) (y j)) A - (ev (x j) A + ev (y j) A)/2)
      l (𝓝 0) := by
  apply h.mixture (by norm_num) _ ha
  filter_upwards [hx,hy] with j hx' hy'
  norm_num [hx',hy']

/-- Even varying amplitudes and relative phases are allowed. -/
theorem Incoherent.weighted_mixture (h : Incoherent l x y)
    (hx : ∀ᶠ j in l, ‖x j‖ = 1) (hy : ∀ᶠ j in l, ‖y j‖ = 1)
    (hpq : ∀ᶠ j in l, ‖p j‖^2 + ‖q j‖^2 = 1) (ha : QuasiLocal A) :
    (∀ᶠ j in l, ‖superpose (p j • x j) (q j • y j)‖ = 1) ∧
    Tendsto (fun j => ev (superpose (p j • x j) (q j • y j)) A -
      (‖p j‖^2 * ev (x j) A + ‖q j‖^2 * ev (y j) A)) l (𝓝 0) := by
  have he : ∀ᶠ j in l, ‖p j • x j‖^2 + ‖q j • y j‖^2 = 1 := by
    filter_upwards [hx,hy,hpq] with j hx' hy' hj
    rwa [norm_smul,norm_smul,hx',hy',mul_one,mul_one]
  refine ⟨(h.scaled hpq).superpose_unit zero_lt_one he,?_⟩
  simpa only [scale_eval,div_one] using (h.scaled hpq).mixture zero_lt_one he ha

#print axioms Incoherent.sum_sq
#print axioms Incoherent.equal_mixture
#print axioms Incoherent.weighted_mixture

end ADM.Quantum.Osgood.Pair.Central
