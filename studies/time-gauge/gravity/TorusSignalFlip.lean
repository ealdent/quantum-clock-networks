import TorusSignalSeparate

/-! # Sign symmetries and cancellation of the wave-free contribution -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Signal
open Filter MeasureTheory Set
open scoped Topology Real ContDiff BigOperators ComplexConjugate InnerProductSpace ENNReal
set_option synthInstance.maxHeartbeats 245000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1100000
open LatticeCharge (Site)
variable (g : Fin 5) (j : Site)

private def coeffSign (s t : ℝ) : AllMode → ℂ
  | .inl i => if i = g then s else 1
  | .inr p => if p.1 = j then t else 1

theorem sign_law {s t : ℝ} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) :
    (law AllMode).map (change g j s t) = law AllMode := by
  have he : change g j s t = (fun z i => coeffSign g j s t i * z i) := by
    funext z i
    cases i <;> simp only [change,coeffSign] <;> split <;> simp [Complex.real_smul]
  have hn (i : AllMode) : ‖coeffSign g j s t i‖ = 1 := by
    cases i <;> rcases hs with rfl|rfl <;> rcases ht with rfl|rfl <;>
      simp only [coeffSign] <;> split <;> simp
  have hm (i : AllMode) : Measurable (fun z : ℂ => coeffSign g j s t i * z) :=
    measurable_id.const_mul _
  rw [he,law,Measure.infinitePi_map_pi _ hm]
  congr 1
  funext i
  exact plane_turn _ (hn i)

theorem weight_change (s : ℝ) {t : ℝ} (ht : t = 1 ∨ t = -1) (z : Labels) :
    weight g j (change g j s t z) = s * weight g j z := by
  rcases ht with rfl|rfl <;>
    simp [weight,shear,kernel,plus,minus,change,mul_assoc]

def witness (f : Labels → ℝ) : ℝ := ∫ z, weight g j z * f z ∂law AllMode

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
    (hb : ∀ z, |F u z| ≤ B) (hK : (∫ z, kernel j z ∂law AllMode) = 0) :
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
      erase g j s hf hK]
    ring
  have he (z : Labels) : weight g j z * stencil g j F u z = (D 1 z-D (-1) z)/(4*u^3) := by
    unfold D φ stencil stagger
    ring
  simp_rw [he]
  rw [integral_div,integral_sub (hD 1) (hD (-1)),hE 1 (Or.inl rfl),hE (-1) (Or.inr rfl)]
  ring

#print axioms sign_law
#print axioms stencil_integral
end ADM.Quantum.AntiWick.Infinite.Signal
