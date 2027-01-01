import GowdyArealFourier

/-! # Identification of the scalar integral on all integrable L² inputs

Pair with a modulated Gaussian. Its Fourier integral formula holds on
the coherent span. Fubini and uniqueness of integrable densities then
identify the L² transform without any integrability assumption on its
pointwise candidate. -/

noncomputable section
namespace ADM.Gowdy.VolumeTrace
open History MeasureTheory Set Filter ArealFourier
open scoped Topology InnerProductSpace ComplexConjugate ENNReal
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000

private theorem kernel_swap {x y : Weyl.H} (hx : Integrable (⇑x)) (hy : Integrable (⇑y)) :
    Integrable (fun q : ℝ => Weyl.integralF x q * conj (y q)) ∧
      (∫ q : ℝ, Weyl.integralF x q * conj (y q)) =
      ∫ k : ℝ, x k * conj (Weyl.integralF y (-k)) := by
  let f : ℝ → ℝ → ℂ := fun q k => Weyl.phase (-q*k) * (conj (y q) * x k)
  have hi : Integrable (Function.uncurry f) ((volume : Measure ℝ).prod volume) := by
    have hc : Continuous (fun z : ℝ × ℝ => Weyl.phase (-z.1 * z.2)) :=
      Weyl.phase_cont.comp (continuous_fst.neg.mul continuous_snd)
    have hconj : Integrable (fun q => conj (y q)) :=
      hy.mono (Complex.continuous_conj.comp_aestronglyMeasurable hy.1)
        (ae_of_all _ fun t => (Complex.norm_conj (y t)).le)
    exact (hconj.mul_prod hx).bdd_mul hc.aestronglyMeasurable
      ⟨1,fun _ => (Weyl.phase_norm _).le⟩
  let d := (((Real.sqrt (2*Real.pi))⁻¹ : ℝ) : ℂ)
  have he (q : ℝ) : Weyl.integralF x q * conj (y q) = d * ∫ k : ℝ, f q k := by
    rw [Weyl.integralF,mul_assoc,← integral_mul_const]
    congr 1
    apply integral_congr_ae
    exact ae_of_all _ fun k => by dsimp only [f]; ring
  refine ⟨(hi.integral_prod_left.const_mul d).congr (ae_of_all _ fun q => (he q).symm),?_⟩
  calc
    _ = d * ∫ q : ℝ, ∫ k : ℝ, f q k := by simp_rw [he,integral_const_mul]
    _ = d * ∫ k : ℝ, ∫ q : ℝ, f q k := by rw [integral_integral_swap hi]
    _ = _ := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      refine ae_of_all _ fun k => ?_
      dsimp only
      rw [Weyl.integralF,map_mul,Complex.conj_ofReal,← integral_conj,mul_left_comm (x k),
        ← integral_const_mul (x k)]
      congr 1
      apply integral_congr_ae
      refine ae_of_all _ fun q => ?_
      have he : conj (Weyl.phase (- -k*q)) = Weyl.phase (-q*k) := by
        change star (Weyl.phase _) = _
        rw [Weyl.phase_star,show -(- -k*q) = -q*k by ring]
      dsimp only [f]
      rw [map_mul,he]
      ring

private theorem orbit_mem (p : ℝ) : Weyl.W 0 p Weyl.vacuum ∈ Weyl.fourierDomain :=
  Submodule.subset_span ⟨(0,p),rfl⟩

private theorem modulated_int {f : ℝ → ℂ} (hf : Integrable f) (p : ℝ) :
    Integrable (fun q : ℝ => Weyl.phase (p*q) * f q) :=
  hf.bdd_mul (Weyl.phase_cont.comp
    (continuous_const.mul continuous_id)).aestronglyMeasurable ⟨1,fun _ => (Weyl.phase_norm _).le⟩

private theorem weighted_output {x : Weyl.H} (hx : Integrable (⇑x)) (p : ℝ) :
    (∫ q : ℝ, Weyl.integralF x q * conj (Weyl.W 0 p Weyl.vacuum q)) =
      ∫ q : ℝ, Weyl.fourier x q * conj (Weyl.W 0 p Weyl.vacuum q) := by
  let y := Weyl.W 0 p Weyl.vacuum
  obtain ⟨hy,hf⟩ := Weyl.inverse_formula y (orbit_mem p)
  have he := (kernel_swap hx hy).2
  rw [he]
  calc
    _ = ⟪Weyl.fourier.symm y,x⟫_ℂ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hf] with k hk
      rw [RCLike.inner_apply,hk]
    _ = ⟪y,Weyl.fourier x⟫_ℂ := by
      rw [← Weyl.fourier.symm.inner_map_map y (Weyl.fourier x),
        LinearIsometryEquiv.symm_apply_apply]
    _ = _ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      exact ae_of_all _ fun q => RCLike.inner_apply _ _

theorem scalar_formula {x : Weyl.H} (hx : Integrable (⇑x)) :
    ⇑(Weyl.fourier x) =ᵐ[volume] Weyl.integralF x := by
  have hv : Integrable (⇑Weyl.vacuum) := (Weyl.inverse_formula Weyl.vacuum
    (Submodule.subset_span (show Weyl.vacuum ∈ Set.range (Weyl.orbit Weyl.vacuum) from
      ⟨(0,0),by rw [Weyl.orbit,Weyl.W_zero]⟩))).1
  have hi := (kernel_swap hx hv).1
  have hj : Integrable (fun q : ℝ => Weyl.fourier x q * conj (Weyl.vacuum q)) := by
    simpa only [RCLike.inner_apply] using
      (L2.integrable_inner (𝕜 := ℂ) Weyl.vacuum (Weyl.fourier x))
  have hz := Weyl.fourier_zero (hi.sub hj) (by
    intro p
    simp only [Pi.sub_apply,mul_sub]
    rw [integral_sub (modulated_int hi p) (modulated_int hj p)]
    apply sub_eq_zero.mpr
    have he (f : ℝ → ℂ) :
        (∫ q : ℝ, Weyl.phase (p*q) * (f q * conj (Weyl.vacuum q))) =
          ∫ q : ℝ, f q * conj (Weyl.W 0 (-p) Weyl.vacuum q) := by
      apply integral_congr_ae
      filter_upwards [Weyl.W_ae 0 (-p) Weyl.vacuum] with q hq
      rw [hq,Weyl.action,zero_div,sub_zero,map_mul]
      have hc : conj (Weyl.phase (-p*q)) = Weyl.phase (p*q) := by
        change star (Weyl.phase _) = _
        rw [Weyl.phase_star,neg_mul,neg_neg]
      rw [hc]
      ring
    rw [he,he,weighted_output hx])
  filter_upwards [hz,Weyl.vacuum_ne] with q hq hvq
  exact (mul_right_cancel₀ (by simpa using hvq : conj (Weyl.vacuum q) ≠ 0)
    (sub_eq_zero.mp hq)).symm

#print axioms scalar_formula

end ADM.Gowdy.VolumeTrace
