import GowdyArealCovariantLaw
import GowdyArealCovariantLaunch

/-! # One finite energy band suffices for arbitrary log areas -/
noncomputable section
namespace ADM.Gowdy.ArealCovariant
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open History MeasureTheory ArealHilbert ArealFree ArealEnergy
open ArealMass (M)
open Real
open scoped InnerProductSpace ENNReal
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open ArealReadout (position position_ae)
open ArealNested
variable [CompleteSpace E]

variable (e : Sign)

def reading (a q : ℝ) := a + e.val*q

theorem measurable_error (a b δ : ℝ) :
    MeasurableSet {q : ℝ | δ ≤ |reading e a q - b|} := by
  unfold reading
  exact measurableSet_le measurable_const (by fun_prop)

theorem centered (a b δ : ℝ) :
    (fun q : ℝ => q + e.val*(b-a)) ⁻¹' {q : ℝ | δ ≤ |reading e a q - b|} =
      {q : ℝ | δ ≤ |q|} := by
  ext q
  change δ ≤ |reading e a (q + e.val*(b-a)) - b| ↔ δ ≤ |q|
  have hr : reading e a (q + e.val*(b-a)) - b = e.val*q := by
    unfold reading
    linear_combination (b-a)*e.property
  have hu : |e.val| = 1 := by
    rcases cases_sign e with h|h <;> rw [h] <;> norm_num
  rw [hr,abs_mul,hu,one_mul]

theorem calibrated {a b δ : ℝ} (μ ν : Measure ℝ)
    (h : μ = ν.map (fun q => q + e.val*(b-a))) :
    μ {q | δ ≤ |reading e a q - b|} = ν {q | δ ≤ |q|} := by
  rw [h,Measure.map_apply (by fun_prop) (measurable_error e a b δ),centered]

theorem calibration (a b δ : ℝ) (x : Full) :
    probability ((dynamics e).U a b x) {q | δ ≤ |reading e a q - b|} =
      probability x {q | δ ≤ |q|} :=
  calibrated e _ _ (gravity_law e a b x)

theorem pulse {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    ∃ f : Weyl.H, Positive f ∧ ‖f‖ = 1 ∧
      (∃ K : ℝ, 0 < K ∧ ∀ᵐ k ∂volume, k ∉ Set.Icc 0 K → f k = 0) ∧
      ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (x : Kin H), ‖x‖ = 1 → ‖launch f x‖ = 1 ∧
          probability (launch f x) {q | δ ≤ |q|} < ENNReal.ofReal η := by
  obtain ⟨f,hp,hn,he,hK⟩ := ArealSharp.sharp (1:ℂ) norm_one hδ (sqrt_pos.mpr hη)
  refine ⟨f,hp,hn,hK,?_⟩
  intro H _ _ _ x hx
  constructor
  · rw [launch_norm hp,hn,hx,one_mul]
  · rw [launch_law hp x (ArealWindow.lastEvent δ),hx,mul_one]
    exact (ENNReal.ofReal_lt_ofReal_iff hη).mpr ((Real.lt_sqrt (norm_nonneg _)).mp he)

/-- The bandwidth and preparation are chosen before the (unbounded)
unknown reading, the orientation and the state of geometry and radiation. -/
theorem uniform (D : Sign → Dynamics (Packet E))
    (hc : ∀ (s : Sign) (a b δ : ℝ) (x : Packet E),
      probability ((D s).U a b x) {q | δ ≤ |reading s a q - b|} =
        probability x {q | δ ≤ |q|}) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    ∃ K : ℝ, 0 < K ∧ ∃ f : Weyl.H, ‖f‖ = 1 ∧
      ∀ x : Kin E, ‖x‖ = 1 →
        ‖launch f x‖ = 1 ∧ channel false (launch f x) = 0 ∧
        (∀ᵐ l : ℝ, ∀ᵐ k : ℝ, k ∉ Set.Icc 0 K → channel true (launch f x) l k = 0) ∧
        ∀ (s : Sign) (a b : ℝ), probability ((D s).U a b (launch f x))
          {q | δ ≤ |reading s a q - b|} < ENNReal.ofReal η := by
  obtain ⟨f,hp,hn,⟨K,hK,hf⟩,h⟩ := pulse hδ hη
  refine ⟨K,hK,f,hn,?_⟩
  intro x hx
  obtain ⟨hu,hb⟩ := h x hx
  refine ⟨hu,launch_minus f x,?_,?_⟩
  · have hq := seed_cutoff hf x
    exact (congrArg (fun y : Packet E => ∀ᵐ l : ℝ, ∀ᵐ k : ℝ, k ∉ Set.Icc 0 K → y l k = 0)
      (launch_plus hp x)).mpr hq
  · intro s a b
    exact (hc s a b δ _).trans_lt hb

theorem global_clock {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    ∃ K : ℝ, 0 < K ∧ ∃ f : Weyl.H, ‖f‖ = 1 ∧
      ∀ x : Kin Physical.fixed, ‖x‖ = 1 →
        ‖launch f x‖ = 1 ∧ channel false (launch f x) = 0 ∧
        (∀ᵐ l : ℝ, ∀ᵐ k : ℝ, k ∉ Set.Icc 0 K → channel true (launch f x) l k = 0) ∧
        ∀ (s : Sign) (a b : ℝ), probability ((dynamics s).U a b (launch f x))
          {q | δ ≤ |reading s a q - b|} < ENNReal.ofReal η :=
  uniform dynamics calibration hδ hη

#print axioms measurable_error
#print axioms centered
#print axioms calibrated
#print axioms calibration
#print axioms pulse
#print axioms uniform
#print axioms global_clock

end ADM.Gowdy.ArealCovariant
