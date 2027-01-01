import GowdyArealSwitchError

/-! # Resolution transfers in either direction -/
noncomputable section
namespace ADM.Gowdy.ArealSwitch
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 140000
set_option maxRecDepth 3000

open History MeasureTheory ArealHilbert ArealCovariant
open Physical (fixed)
open scoped InnerProductSpace
variable (e : Sign)

open ArealPrice
open scoped ENNReal

theorem accurate_iff (a δ η : ℝ) (z : Universe e) :
    Accurate (atLog e a z) δ η ↔
      ∀ q : ℝ, areaLaw (state e q z) {b | δ ≤ |reading e a q-b|} < ENNReal.ofReal η := by
  constructor
  · exact fun h q => (same_error e a q δ z).trans_lt h
  · exact fun h => (same_error e a 0 δ z).symm.trans_lt (h 0)

theorem switch_cost {z : Universe e} {δ η : ℝ} (hδ : 0 < δ) (hη : 0 ≤ η)
    (hh : η < 1/2) (hz : ‖z‖ = 1) (a q : ℝ)
    (hp : areaLaw (state e q z) {b | δ ≤ |reading e a q-b|} < ENNReal.ofReal η) :
    0 < ArealSpeed.gap η / 2 ∧
      ENNReal.ofReal ((ArealSpeed.gap η / 2)/δ) ≤ ArealSpeed.mean (atLog e a z) := by
  exact cost_lower (x := atLog e a z) hδ hη hh (((atLog e a).norm_map z).trans hz)
    ((same_error e a q δ z).symm.trans_lt hp)

theorem prepare {a δ η K : ℝ} {y : Full} (hn : ‖y‖ = 1)
    (hb : ArealSpeed.Band K y) (hp : Accurate y δ η) :
    ∃ z : Universe e, ‖z‖ = 1 ∧ atLog e a z = y ∧ ArealSpeed.Band K (atLog e a z) ∧
      ∀ q : ℝ, areaLaw (state e q z) {b | δ ≤ |reading e a q-b|} < ENNReal.ofReal η := by
  let z := (atLog e a).symm y
  have hz : atLog e a z = y := (atLog e a).apply_symm_apply y
  refine ⟨z,((atLog e a).symm.norm_map y).trans hn,hz,?_,(accurate_iff e a δ η z).mp ?_⟩
  · rw [hz]
    exact hb
  · rw [hz]
    exact hp

theorem switch_pulse {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → ∃ f : Weyl.H, ‖f‖ = 1 ∧
      ∀ a : ℝ, ∀ x : Kin fixed, ‖x‖ = 1 → ∃ z : Universe e, ‖z‖ = 1 ∧
        atLog e a z = launch f x ∧ ArealSpeed.Band (C/δ) (atLog e a z) ∧
        ∀ q : ℝ, areaLaw (state e q z) {b | δ ≤ |reading e a q-b|} < ENNReal.ofReal η := by
  refine (cost_upper (E := fixed) hη).imp fun C hC => ⟨hC.1,fun δ hd => ?_⟩
  refine (hC.2 δ hd).imp fun f hf => ⟨hf.1,fun a x hx => ?_⟩
  have hs := hf.2 x hx
  exact prepare e (a := a) hs.1 hs.2.1 hs.2.2.2

#print axioms accurate_iff
#print axioms switch_cost
#print axioms prepare
#print axioms switch_pulse

end ADM.Gowdy.ArealSwitch
