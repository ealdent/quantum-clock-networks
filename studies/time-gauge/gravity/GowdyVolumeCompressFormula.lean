import GowdyVolumeCompressBase
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # Identifying an explicit square-integrable Fourier transform

The scalar Fourier formula supplied on the coherent-state span suffices.
Testing against the span and applying Fubini identifies the transform of
an integrable L² input from a candidate square-integrable formula. -/

noncomputable section
namespace ADM.Gowdy.VolumeCompress
open History MeasureTheory Set Filter ArealEnergy ArealFourier ArealWindow ArealHardy
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1050000
set_option maxRecDepth 3000

private theorem kernel_swap {x y : Weyl.H} (hx : Integrable (⇑x)) (hy : Integrable (⇑y)) :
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
  calc
    _ = d * ∫ q : ℝ, ∫ k : ℝ, f q k := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      refine ae_of_all _ fun q => ?_
      dsimp only
      rw [Weyl.integralF,mul_assoc,← integral_mul_const]
      congr 1
      apply integral_congr_ae
      exact ae_of_all _ fun k => by dsimp only [f]; ring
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

theorem fourier_formula {x : Weyl.H} {g : ℝ → ℂ} (hx : Integrable (⇑x))
    (hg : MemLp g 2 volume) (he : ∀ q, Weyl.integralF x q = g q) :
    ⇑(Weyl.fourier x) =ᵐ[volume] g := by
  have hi (y : Weyl.H) (hy : y ∈ Weyl.fourierDomain) :
      ⟪y,hg.toLp g⟫_ℂ = ⟪y,Weyl.fourier x⟫_ℂ := by
    obtain ⟨h₁,h₂⟩ := Weyl.inverse_formula y hy
    rw [← Weyl.fourier.symm.inner_map_map y (Weyl.fourier x),
      LinearIsometryEquiv.symm_apply_apply,L2.inner_def,L2.inner_def]
    refine Eq.trans ?_ ((kernel_swap hx h₁).trans ?_)
    · apply integral_congr_ae
      filter_upwards [hg.coeFn_toLp] with q hq
      rw [RCLike.inner_apply,hq,he]
    · apply integral_congr_ae
      filter_upwards [h₂] with k hk
      rw [RCLike.inner_apply,hk]
  have hu : hg.toLp g = Weyl.fourier x := by
    apply ext_inner_left ℂ
    intro y
    have hy : y ∈ closure (↑Weyl.fourierDomain : Set Weyl.H) := by
      change y ∈ Weyl.fourierDomain.topologicalClosure
      rw [Weyl.fourier_dense]
      exact Submodule.mem_top
    exact closure_minimal (t := {z : Weyl.H | ⟪z,hg.toLp g⟫_ℂ = ⟪z,Weyl.fourier x⟫_ℂ})
      (fun z hz => hi z hz) (isClosed_eq (continuous_id.inner continuous_const)
        (continuous_id.inner continuous_const)) hy
  rw [← hu]
  exact hg.coeFn_toLp

#print axioms fourier_formula

end ADM.Gowdy.VolumeCompress
