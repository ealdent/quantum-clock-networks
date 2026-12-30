import DensityCovADMWords
import HalfLapseBrackets
import MetricOrdering

/-! # Spatially symmetric realizations of the ADM mixed bracket

The normal generators here are the actual polynomial wave operators.
On an exactly invariant state the statements use only spatial symmetry
and domain membership of its normal transitions.
-/
noncomputable section
namespace ADM.Quantum.DensityCov
open TorusSpace Wheeler HJ ADM.Quantum.Half
open scoped InnerProductSpace
set_option synthInstance.maxHeartbeats 205000
set_option maxHeartbeats 1000000

theorem axis_div (i : Fin 3) (h : R) : chart.div (Positivity.axisShift i h) = chart.d i h := by
  have e (k : Fin 3) : chart.d k (Positivity.axisShift i h k) =
      if k = i then chart.d i h else 0 := by
    by_cases hk : k = i <;> simp [Positivity.axisShift,hk]
  simp [Electric.Chart.div,e]

theorem rate_axis (w : ℝ) (i : Fin 3) (h f : R) :
    rate w (Positivity.axisShift i h) f = ρ w i h f := by
  rw [rate,Positivity.axis_dir,axis_div]
  rfl

variable (u : Interaction) (Λ : ℝ) {F : L} {w : ℝ}

/-- Specialization of the abstract mixed bracket to all three ADM axes. -/
def weighted (hf : DensityFactor F w) : System w Wave where
  normal := weightedH u Λ F
  spatial i h := D (Positivity.axisShift i h)
  add f g p := by rw [map_add,LinearMap.add_apply]
  scale c f p := by
    rw [map_smul,LinearMap.smul_apply]
    apply Subtype.ext
    funext z
    simp only [Submodule.coe_smul_of_tower,Pi.smul_apply,Complex.real_smul,smul_eq_mul]
  bracket i h f p := by
    have e := LinearMap.congr_fun (weighted_DH u Λ F f (Positivity.axisShift i h) hf) p
    rwa [LinearMap.sub_apply,Module.End.mul_apply,Module.End.mul_apply,
      LinearMap.smul_apply,rate_axis] at e

theorem weighted_one (f : R) : weightedH u Λ 1 f = H u Λ f := by
  change localH u Λ (region.constant f * 1) = _
  rw [mul_one,localH_const]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {J : Wave →ₗ[ℂ] E} {W : Submodule ℂ Wave} {p : Wave}

local instance admReal : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E

theorem weighted_core (hf : DensityFactor F w)
    (hn : ∀ f {q}, q ∈ W → weightedH u Λ F f q ∈ W)
    (hs : ∀ X {q}, q ∈ W → D X q ∈ W)
    (hd : ∀ X, SymmetricOn W J (D X)) : (weighted u Λ hf).Core W J where
  normal := hn
  spatial i h := hs (Positivity.axisShift i h)
  symmetric i h := hd (Positivity.axisShift i h)

/-- Exact spatial invariance. The domain itself need not be invariant. -/
theorem weighted_covariant (hf : DensityFactor F w) (hp : ∀ X, D X p = 0)
    (hm : ∀ f, weightedH u Λ F f p ∈ W) (hd : ∀ X, SymmetricOn W J (D X)) :
    ComplexInvariant w ((weighted u Λ hf).transition J p) :=
  (weighted u Λ hf).exact_covariant J p (fun i h => hp (Positivity.axisShift i h))
    (fun i h f g => hd (Positivity.axisShift i h) (hm f) (hm g))

/-- Quotient invariance instead of exact invariance, with null preservation. -/
theorem weighted_quotient (hf : DensityFactor F w)
    (hc : (weighted u Λ hf).Core W J) (hn : ∀ f, Descends W J (weightedH u Λ F f))
    (hm : p ∈ W) (hp : ∀ X, J (D X p) = 0) :
    ComplexInvariant w ((weighted u Λ hf).transition J p) :=
  hc.quotient hn hm (fun i h => hp (Positivity.axisShift i h))

theorem weighted_null (hf : DensityFactor F w) (hp : ∀ X, D X p = 0)
    (hm : ∀ f, weightedH u Λ F f p ∈ W) (hd : ∀ X, SymmetricOn W J (D X))
    (hh : w ≠ 1/2) (ho : w ≠ 1) (f : R) : J (weightedH u Λ F f p) = 0 :=
  LinearMap.congr_fun ((weighted_covariant u Λ hf hp hm hd).zero hh ho) f

/-- The constant smearing detects the entire one-step map at every weight. -/
theorem unit_detects (hf : DensityFactor F w) (hp : ∀ X, D X p = 0)
    (hm : ∀ f, weightedH u Λ F f p ∈ W) (hd : ∀ X, SymmetricOn W J (D X))
    (hz : J (weightedH u Λ F 1 p) = 0) (f : R) : J (weightedH u Λ F f p) = 0 :=
  LinearMap.congr_fun ((weighted_covariant u Λ hf hp hm hd).real.unit_detects hz) f

theorem ordinary_null (hp : ∀ X, D X p = 0) (hm : ∀ f, H u Λ f p ∈ W)
    (hd : ∀ X, SymmetricOn W J (D X)) (f : R) : J (H u Λ f p) = 0 := by
  rw [← weighted_one]
  exact weighted_null u Λ constant_density hp (by simpa only [weighted_one] using hm)
    hd (by norm_num) (by norm_num) f

theorem half_covariance (hp : ∀ X, D X p = 0) (hm : ∀ f, halfH u Λ f p ∈ W)
    (hd : ∀ X, SymmetricOn W J (D X)) (f g : R) :
    ⟪J (halfH u Λ f p),J (halfH u Λ g p)⟫_ℂ =
      ((‖J (halfH u Λ 1 p)‖^2 * avg (f*g) : ℝ) : ℂ) :=
  (weighted_covariant u Λ factor_density hp hm hd).half f g

theorem half_injective (hp : ∀ X, D X p = 0) (hm : ∀ f, halfH u Λ f p ∈ W)
    (hd : ∀ X, SymmetricOn W J (D X)) (h1 : J (halfH u Λ 1 p) ≠ 0) :
    Function.Injective (fun f => J (halfH u Λ f p)) :=
  (weighted_covariant u Λ factor_density hp hm hd).real.half_injective
    (fun e => h1 (LinearMap.congr_fun e 1))

theorem half_orthogonal (hp : ∀ X, D X p = 0) (hm : ∀ f, halfH u Λ f p ∈ W)
    (hd : ∀ X, SymmetricOn W J (D X)) {q : Wave} (hq : q ∈ W)
    (hfix : ∀ X, J (D X q) = 0) (f : R) :
    ⟪J q,J (halfH u Λ f p)⟫_ℂ = 0 := by
  apply System.orthogonal (A := weighted u Λ factor_density) (p := p) (by norm_num)
  · intro i h g
    change J (halfH u Λ g (D (Positivity.axisShift i h) p)) = 0
    rw [hp,map_zero,map_zero]
  · exact fun i h => hfix (Positivity.axisShift i h)
  · exact fun i h g => hd (Positivity.axisShift i h) hq (hm g)

theorem whole_mean (hp : ∀ X, D X p = 0) (hm : ∀ f, wholeH u Λ f p ∈ W)
    (hd : ∀ X, SymmetricOn W J (D X)) (f : R) :
    J (wholeH u Λ f p) = (avg f : ℂ) • J (wholeH u Λ 1 p) :=
  (weighted_covariant u Λ reciprocal_density hp hm hd).one f

theorem whole_covariance (hp : ∀ X, D X p = 0) (hm : ∀ f, wholeH u Λ f p ∈ W)
    (hd : ∀ X, SymmetricOn W J (D X)) (f g : R) :
    ⟪J (wholeH u Λ f p),J (wholeH u Λ g p)⟫_ℂ =
      ((‖J (wholeH u Λ 1 p)‖^2 * avg f * avg g : ℝ) : ℂ) := by
  rw [whole_mean u Λ hp hm hd f,whole_mean u Λ hp hm hd g,
    inner_smul_left,inner_smul_right,Complex.conj_ofReal,inner_self_eq_norm_sq_to_K]
  change (avg f : ℂ) * ((avg g : ℂ) * (‖J (wholeH u Λ 1 p)‖ : ℂ)^2) = _
  push_cast
  ring

#print axioms weighted
#print axioms weighted_covariant
#print axioms weighted_quotient
#print axioms weighted_null
#print axioms unit_detects
#print axioms ordinary_null
#print axioms half_injective
#print axioms half_covariance
#print axioms half_orthogonal
#print axioms whole_mean
#print axioms whole_covariance
end ADM.Quantum.DensityCov
