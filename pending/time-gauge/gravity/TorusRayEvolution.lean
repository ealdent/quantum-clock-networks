import TorusRayEvolutionUniform

/-! # Phase of a scalar propagator from approximate eigenvectors -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Ray
open Filter MeasureTheory Set
open scoped Topology Real ContDiff BigOperators ComplexConjugate InnerProductSpace ENNReal
set_option synthInstance.maxHeartbeats 245000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1100000

open TorusUnitary (Path)
attribute [local instance] TorusUnitary.Path.realE
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private def drift (κ r : ℝ) (h : ℝ → ℝ) (v : ℝ) : ℂ :=
  Complex.exp (-Complex.I * (κ : ℂ) * ((∫ y in r..v, h y : ℝ) : ℂ))

private theorem drift_norm (κ r : ℝ) (h : ℝ → ℝ) (v : ℝ) :
    ‖drift κ r h v‖ = 1 := by
  rw [drift, Complex.norm_exp]
  simp only [Complex.mul_re, Complex.neg_re, Complex.I_re, Complex.ofReal_im,
    neg_zero,zero_mul,mul_zero,sub_zero,Real.exp_zero]

private theorem drift_derivative (κ r : ℝ) (h : ℝ → ℝ) (hc : Continuous h) (v : ℝ) :
    HasDerivAt (drift κ r h) (drift κ r h v * (-Complex.I * (κ : ℂ) * (h v : ℂ))) v := by
  have hd := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable r v)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  exact (hd.ofReal_comp.const_mul (-Complex.I * (κ : ℂ))).cexp

private theorem backward_derivative (A : TorusUnitary.Path E) (κ r t : ℝ)
    (h : ℝ → ℝ) (hc : Continuous h) (x : E) (v : ℝ) :
    HasDerivAt (fun u => drift κ r h u • A.U κ u t x)
      (-(drift κ r h v * (-Complex.I * (κ : ℂ))) •
        (A.U κ v t (A.H v x - (h v : ℂ) • x))) v := by
  let L := (ContinuousLinearMap.apply ℂ E x).restrictScalars ℝ
  have hu : HasDerivAt (fun u => A.U κ u t x)
      (-(A.U κ v t (A.generator κ v x))) v :=
    L.hasFDerivAt.comp_hasDerivAt v (A.U_reverse_derivative κ v t)
  convert (drift_derivative κ r h hc v).smul hu using 1
  rw [A.generator_apply,map_smul,map_sub,map_smul,neg_smul,smul_sub,smul_smul,
    smul_neg,smul_smul,neg_sub,sub_eq_add_neg,add_comm,mul_assoc]

#print axioms backward_derivative

/-- The endpoint error is at most the interval length times the uniform
generator error. The branch only needs to be continuous on the interval. -/
theorem approximate_phase (A : TorusUnitary.Path E) (κ : ℝ) {r t : ℝ} (hr : r ≤ t)
    (h : ℝ → ℝ) (hc : ContinuousOn h (Icc r t)) (x : E) {ε : ℝ}
    (ha : ∀ v ∈ Icc r t, ‖A.H v x - (h v : ℂ) • x‖ ≤ ε) :
    ‖Complex.exp (-Complex.I * (κ : ℂ) * ((∫ y in r..t, h y) : ℂ)) • x - A.U κ r t x‖ ≤
      |κ| * ε * ‖t - r‖ := by
  let g : ℝ → ℝ := fun v => h (max r (min t v))
  have cg : Continuous g := hc.comp_continuous (f := fun v => max r (min t v))
    (by fun_prop) (fun v => ⟨le_max_left _ _,max_le hr (min_le_left _ _)⟩)
  have eg : EqOn g h (Icc r t) := by
    intro v hv
    simp only [g,min_eq_right hv.2,max_eq_right hv.1]
  let f : ℝ → E := fun v => drift κ r g v • A.U κ v t x
  have hd : ∀ v ∈ Icc r t, DifferentiableAt ℝ f v :=
    fun v _ => (backward_derivative A κ r t g cg x v).differentiableAt
  have hb : ∀ v ∈ Icc r t, ‖deriv f v‖ ≤ |κ| * ε := by
    intro v hv
    dsimp only [f]
    rw [(backward_derivative A κ r t g cg x v).deriv,norm_smul,norm_neg,norm_mul,
      drift_norm,one_mul,norm_mul,norm_neg,Complex.norm_I,one_mul,Complex.norm_real,
      Real.norm_eq_abs,A.U_norm,eg hv]
    exact mul_le_mul_of_nonneg_left (ha v hv) (abs_nonneg κ)
  have e := (convex_Icc r t).norm_image_sub_le_of_norm_deriv_le hd hb
    (left_mem_Icc.mpr hr) (right_mem_Icc.mpr hr)
  have ei : (∫ y in r..t, g y) = ∫ y in r..t, h y :=
    intervalIntegral.integral_congr (by rwa [uIcc_of_le hr])
  rw [intervalIntegral.integral_ofReal]
  simpa [f,drift,ei] using e

#print axioms approximate_phase

/-- If the propagator is scalar, each continuous real branch admitting
simultaneous approximate eigenvectors fixes its scalar exactly. -/
theorem scalar_phase (A : TorusUnitary.Path E) (κ : ℝ) {r t : ℝ} (hr : r ≤ t)
    (h : ℝ → ℝ) (hc : ContinuousOn h (Icc r t))
    (ha : ∀ ε : ℝ, 0 < ε → ∃ x : E, ‖x‖ = 1 ∧ ∀ v ∈ Icc r t,
      ‖A.H v x - (h v : ℂ) • x‖ ≤ ε)
    {z : ℂ} (hz : ∀ x : E, A.U κ r t x = z • x) :
    z = Complex.exp (-Complex.I * (κ : ℂ) * ((∫ y in r..t, h y) : ℂ)) := by
  let w := Complex.exp (-Complex.I * (κ : ℂ) * ((∫ y in r..t, h y) : ℂ))
  have hp : ∀ ε : ℝ, 0 < ε → ‖w - z‖ ≤ |κ| * ε * ‖t-r‖ := by
    intro ε he
    obtain ⟨x,hx,hε⟩ := ha ε he
    have e := approximate_phase A κ hr h hc x hε
    rw [hz,← sub_smul,norm_smul,hx,mul_one] at e
    exact e
  have ht : Tendsto (fun ε : ℝ => |κ| * ε * ‖t-r‖) (𝓝[>] 0) (𝓝 0) := by
    have hcont : Continuous (fun ε : ℝ => |κ| * ε * ‖t-r‖) := by fun_prop
    simpa using (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have he : ‖w - z‖ ≤ 0 := by
    apply ge_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact hp ε hε
  exact (sub_eq_zero.mp (norm_le_zero_iff.mp he)).symm

#print axioms scalar_phase

end ADM.Quantum.AntiWick.Infinite.Ray
