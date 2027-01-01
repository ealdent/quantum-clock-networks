import TorusSignalTriple

/-! # The vacuum-to-triple transition has its own two-sided cubic response
in the two independent directions. Only its existence is needed here. -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Signal
open Filter MeasureTheory Set
open scoped Topology Real ContDiff BigOperators ComplexConjugate InnerProductSpace ENNReal
set_option synthInstance.maxHeartbeats 245000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1100000
open LatticeCharge (Site)
namespace Triple
section
variable (g : Fin 5) (j : Site)

theorem sign_integral {f : Labels → ℝ} (hf : Measurable f)
    {s t : ℝ} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) :
    (∫ z, weight g j z * f (change g j s t z) ∂law AllMode) = s * witness g j f := by
  have he : witness g j f =
      ∫ z, weight g j (change g j s t z) * f (change g j s t z) ∂law AllMode := by
    conv_lhs =>
      unfold witness
      rw [← sign_law g j hs ht]
    exact integral_map (clipped_meas g j s t).aemeasurable
      (((weight_good g j).meas.mul hf).aestronglyMeasurable)
  rw [he,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only
  rw [weight_change _ _ _ ht]
  rcases hs with rfl|rfl <;> ring

theorem signed_int {f : Labels → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ z, |f z| ≤ B)
    (s t : ℝ) : Integrable (fun z => weight g j z * f (change g j s t z)) (law AllMode) := by
  have he := (weight_good g j).int.bdd_mul (hf.comp (clipped_meas g j s t)).aestronglyMeasurable
    ⟨B,fun z => by rw [Real.norm_eq_abs]; exact hb _⟩
  simpa only [Function.comp_apply,mul_comm] using he

theorem stencil_integral {F : ℝ → Labels → ℝ} {u B : ℝ} (hf : Measurable (F u))
    (hb : ∀ z, |F u z| ≤ B) :
    (∫ z, weight g j z * stencil g j F u z ∂law AllMode) = witness g j (F u) / u^3 := by
  let φ (s t : ℝ) (z : Labels) := weight g j z * F u (change g j s t z)
  have hi (s t) : Integrable (φ s t) (law AllMode) := signed_int _ _ hf hb _ _
  let D (s : ℝ) (z : Labels) := φ s 1 z + φ s (-1) z - 2*φ s 0 z
  have hD (s : ℝ) : Integrable (D s) (law AllMode) :=
    ((hi s 1).add (hi s (-1))).sub ((hi s 0).const_mul _)
  have hE (s : ℝ) (hs : s = 1 ∨ s = -1) :
      (∫ z, D s z ∂law AllMode) = 2*s*witness g j (F u) := by
    unfold D
    have had : Integrable (fun z => φ s 1 z + φ s (-1) z) (law AllMode) :=
      (hi s 1).add (hi s (-1))
    rw [integral_sub had ((hi s 0).const_mul (2:ℝ)),
      integral_add (hi s 1) (hi s (-1)),integral_const_mul]
    unfold φ
    rw [sign_integral _ _ hf hs (Or.inl rfl),sign_integral _ _ hf hs (Or.inr rfl),
      erase g j s hf hb]
    ring
  have he (z : Labels) : weight g j z * stencil g j F u z = (D 1 z-D (-1) z)/(4*u^3) := by
    unfold D φ stencil stagger
    ring
  simp_rw [he]
  rw [integral_div,integral_sub (hD 1) (hD (-1)),hE 1 (Or.inl rfl),hE (-1) (Or.inr rfl)]
  ring

end

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {g : Fin 5} {j : Site} {F : ℝ → Labels → ℝ} {H : E → ℝ} {K : Set E}
  {d X P Q₀ Q₁ P₀ P₁ : E} (p : Panel g j F H K d X P Q₀ Q₁ P₀ P₁)
include p

theorem integral_limit :
    Tendsto (fun u => witness g j (F u) / u^3) (𝓝[>] (0:ℝ))
      (𝓝 (∫ z, weight g j z * (third H d (wave j Q₀ Q₁ P₀ P₁ z)
        (wave j Q₀ Q₁ P₀ P₁ z) (hom g X P z) / 2) ∂law AllMode)) := by
  obtain ⟨B,_,hb⟩ := p.bound
  let M (z : Labels) := |weight g j z| * (B * ‖shear g z‖ * (‖plus j z‖ + ‖minus j z‖)^2)
  have hi : Integrable M (law AllMode) :=
    ((weight_good g j).abs.mul (((Good.const B).mul (Good.slot _)).mul
      (((Good.slot _).add (Good.slot _)).pow 2))).int
  let G (u : ℝ) (z : Labels) := weight g j z * stencil g j F u z
  have hm : ∀ᶠ u in 𝓝[>] (0:ℝ), AEStronglyMeasurable (G u) (law AllMode) := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hc (s t : ℝ) := (p.measurable u hu).comp (clipped_meas g j s t)
    unfold G stencil stagger
    exact ((weight_good g j).meas.mul
      ((((hc 1 1).add (hc 1 (-1))).sub (measurable_const.mul (hc 1 0))).sub
        (((hc (-1) 1).add (hc (-1) (-1))).sub (measurable_const.mul (hc (-1) 0))) |>.div_const _)
      ).aestronglyMeasurable

  refine Tendsto.congr' (f₁:=fun u => ∫ z, G u z ∂law AllMode) ?_
    (tendsto_integral_filter_of_dominated_convergence M hm ?_ hi ?_)
  · filter_upwards [self_mem_nhdsWithin] with u hu
    obtain ⟨_,hu'⟩ := p.bounded u hu
    exact stencil_integral _ _ (p.measurable u hu) hu'
  · filter_upwards [self_mem_nhdsWithin] with u hu
    filter_upwards with z
    unfold G
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left (hb _ hu z) (abs_nonneg _)
  filter_upwards with z
  exact (p.limit z).const_mul _

#print axioms integral_limit
end Triple
end ADM.Quantum.AntiWick.Infinite.Signal
