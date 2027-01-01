import GowdyArealScaling
import GowdyArealSpeedMomentum
import GowdyArealCovariantHistory

/-! # Matching inverse-resolution energy bounds for the all-area clock -/
noncomputable section
namespace ADM.Gowdy.ArealPrice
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

open ArealCovariant ArealSpeed

def Accurate (x : Packet E) (δ η : ℝ) : Prop :=
  probability x {q | δ ≤ |q|} < ENNReal.ofReal η

theorem at_all_times (x : Full) (δ η : ℝ) :
    Accurate x δ η ↔ ∀ (e : Sign) (a b : ℝ),
      probability ((dynamics e).U a b x)
        {q | δ ≤ |reading e a q - b|} < ENNReal.ofReal η := by
  constructor
  · exact fun h e a b => (calibration e a b δ x).trans_lt h
  · intro h
    let e : Sign := ⟨1, by norm_num⟩
    exact (calibration e 0 0 δ x).symm.trans_lt (h e 0 0)

theorem cost_lower {x : Packet E} {δ η : ℝ} (hδ : 0 < δ) (hη : 0 ≤ η)
    (hh : η < 1/2) (hx : ‖x‖ = 1) (hp : Accurate x δ η) :
    0 < gap η / 2 ∧ ENNReal.ofReal ((gap η / 2)/δ) ≤ ArealSpeed.mean x := by
  have hpos : 0 < gap η / 2 := by
    have h : √η < √(1-η) := Real.sqrt_lt_sqrt hη (by linarith)
    exact div_pos (pow_pos (sub_pos.mpr h) _) (by norm_num)
  refine ⟨hpos,?_⟩
  by_cases hm : ArealSpeed.mean x = ⊤
  · rw [hm]
    exact le_top
  have h := resolution hδ.le hη hh.le hx hm (le_of_lt hp)
  exact (ENNReal.ofReal_le_ofReal ((div_le_iff₀ hδ).mpr
    (show gap η / 2 ≤ (ArealSpeed.mean x).toReal*δ by nlinarith))).trans_eq
      (ENNReal.ofReal_toReal hm)

theorem cost_upper {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → ∃ f : Weyl.H, ‖f‖ = 1 ∧
      ∀ x : Kin E, ‖x‖ = 1 → ‖launch f x‖ = 1 ∧
        Band (C/δ) (launch f x) ∧ ArealSpeed.mean (launch f x) ≤ ENNReal.ofReal (C/δ) ∧
        Accurate (launch f x) δ η := by
  obtain ⟨C,hC,w⟩ := ArealScaling.pulse hη
  refine ⟨C,hC,?_⟩
  intro δ hδ
  obtain ⟨f,hp,hn,hf,he⟩ := w δ hδ
  refine ⟨f,hn,?_⟩
  intro x hx
  have h₁ : ‖launch f x‖ = 1 := by rw [launch_norm hp,hn,hx,one_mul]
  have hb : Band (C/δ) (launch f x) := by
    apply band_one (launch_minus f x)
    rw [launch_plus hp]
    exact seed_cutoff hf x
  refine ⟨h₁,hb,mean_bound (by positivity) h₁ hb,?_⟩
  unfold Accurate
  rw [launch_law hp x (ArealWindow.lastEvent δ),hx,mul_one]
  exact (ENNReal.ofReal_lt_ofReal_iff hη).mpr ((Real.lt_sqrt (norm_nonneg _)).mp he)

#print axioms at_all_times
#print axioms cost_lower
#print axioms cost_upper

end ADM.Gowdy.ArealPrice
