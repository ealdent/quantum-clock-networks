import TorusAntiWickSupport
import TorusQuantumBase
import TorusAtlas

/-! # Phase volume is invariant under the change to standing waves -/
noncomputable section
namespace ADM.Quantum.TorusPhase
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site)
open MeasureTheory TorusQuantum AntiWick
open LatticeAtlas (envelope)
open scoped Real ENNReal BigOperators
open scoped Topology ContDiff ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 970000

variable {S T : Finset Site} {s c r : ℝ}
variable (b : ScaleTT.Frame) (ρ : Width)

def coef : ℝ := Real.sqrt 2 / 2

theorem coef_sq : 2 * coef^2 = 1 := by
  unfold coef
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]

def mix (S : Finset Site) : (Mode S → ℂ) →ₗ[ℝ] (Mode S → ℂ) where
  toFun z
    | .inl i => z (.inl i)
    | .inr (i,true) => coef • (z (.inr (i,true)) + z (.inr (i,false)))
    | .inr (i,false) => coef • (z (.inr (i,true)) - z (.inr (i,false)))
  map_add' x y := by
    funext a
    rcases a with i|⟨i,b⟩
    · rfl
    cases b <;> simp only [Pi.add_apply,smul_add,smul_sub] <;> abel
  map_smul' c x := by
    funext a
    rcases a with i|⟨i,b⟩
    · rfl
    cases b <;> simp only [Pi.smul_apply,RingHom.id_apply,smul_add,smul_sub,smul_comm coef c]

theorem twice (S : Finset Site) : (mix S).comp (mix S) = LinearMap.id := by
  have hh : (2:ℂ) * (coef:ℂ)^2 = 1 := by exact_mod_cast coef_sq
  apply LinearMap.ext
  intro z
  funext a
  rcases a with i|⟨i,b⟩
  · rfl
  cases b <;> simp only [mix,LinearMap.comp_apply,LinearMap.coe_mk,AddHom.coe_mk,
    LinearMap.id_apply,Complex.real_smul]
  · linear_combination z (.inr (i,false)) * hh
  · linear_combination z (.inr (i,true)) * hh

theorem preserving (S : Finset Site) : MeasurePreserving (mix S) := by
  have hd : |LinearMap.det (mix S)| = 1 := by
    have he := congrArg LinearMap.det (twice S)
    rw [LinearMap.det_comp,LinearMap.det_id] at he
    exact (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp (by rw [sq_abs,sq,he,one_pow])
  have hn : LinearMap.det (mix S) ≠ 0 := abs_ne_zero.mp (by rw [hd]; norm_num)
  refine ⟨(mix S).continuous_of_finiteDimensional.measurable,?_⟩
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hn,abs_inv,hd,inv_one,
    ENNReal.ofReal_one,one_smul]

#print axioms twice
#print axioms preserving

end ADM.Quantum.TorusPhase
