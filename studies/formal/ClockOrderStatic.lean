import Formal.ClockOrderLink
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-!
A stationary rival if the whole programmed circuit can be a single coupling.
The two components are orthogonal flag sectors with the *sum* inner product.
No averaging over an external time and no heralding on the flag are needed.
-/
noncomputable section
namespace ClockNetwork.OrderStatic
open scoped InnerProductSpace
open OrderBound OrderLink

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable (U : E ≃ₗᵢ[ℂ] E) (t : ℝ)

def history (x : E) : E × E := (x, (t:ℂ) • U x)
def defect (x : E × E) := x.2 - (t:ℂ) • U x.1

/-- One fixed Hamiltonian, H = defect† defect. -/
def law : E × E →ₗ[ℂ] E × E where
  toFun x := ((-(t:ℂ)) • U.symm (defect U t x), defect U t x)
  map_add' x y := by
    have e : defect U t (x+y) = defect U t x + defect U t y := by
      simp only [defect, Prod.fst_add, Prod.snd_add, map_add, smul_add, sub_add_sub_comm]
    rw [e, map_add, smul_add]
    rfl
  map_smul' a x := by
    simp only [defect, Prod.smul_fst, Prod.smul_snd, map_smul, RingHom.id_apply,
      smul_sub, Prod.smul_mk]
    simp only [map_sub, map_smul, smul_sub]
    simp [smul_comm (t:ℂ) a, smul_comm (-(t:ℂ)) a]

/-- Exact Gram identity for arbitrary pairs proves positivity and symmetry. -/
theorem gram (x y : E × E) :
    ⟪x.1, (law U t y).1⟫_ℂ + ⟪x.2, (law U t y).2⟫_ℂ =
      ⟪defect U t x, defect U t y⟫_ℂ := by
  change ⟪x.1, (-(t:ℂ)) • U.symm (defect U t y)⟫_ℂ + _ =
    ⟪x.2 - (t:ℂ) • U x.1, defect U t y⟫_ℂ
  rw [inner_smul_right, inner_sub_left, inner_smul_left, U.inner_map_eq_flip]
  simp [law, sub_eq_add_neg, add_comm]

theorem kernel (x : E × E) : law U t x = 0 ↔ x = history U t x.1 := by
  constructor
  · intro h
    have h' : defect U t x = 0 := congrArg Prod.snd h
    exact Prod.ext rfl (sub_eq_zero.mp h')
  · intro h
    have h' : x.2 = (t:ℂ) • U x.1 := congrArg Prod.snd h
    simp [law, defect, h']

theorem stationary (x : E) : law U t (history U t x) = 0 :=
  (kernel U t _).mpr rfl

/-- Measure the same output event in both sectors. For an orthogonal
projection P this is the Born probability, using an unnormalized pair. -/
def observed (P : E →ₗ[ℂ] E) (w : E × E) : ℝ :=
  (‖P w.1‖^2 + ‖P w.2‖^2) / (‖w.1‖^2 + ‖w.2‖^2)

def blend (t a b : ℝ) := (a + t^2*b)/(1+t^2)

theorem all_trials (P : E →ₗ[ℂ] E) (x : E) (hx : ‖x‖ = 1) :
    observed P (history U t x) = blend t (‖P x‖^2) (‖P (U x)‖^2) := by
  simp [observed, history, blend, norm_smul, hx, mul_pow, sq_abs]

theorem distance {a b : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1) :
    |blend t a b - b| ≤ 1/(1+t^2) := by
  have h : 0 < 1+t^2 := by positivity
  rw [blend, div_sub' h.ne', abs_div, abs_of_pos h, div_le_div_iff_of_pos_right h, abs_le]
  constructor <;> nlinarith [ha.1, ha.2, hb.1, hb.2]

theorem arbitrary_accuracy {ε : ℝ} (he : 0 < ε) :
    ∃ u : ℝ, ∀ a b : ℝ, a ∈ Set.Icc (0:ℝ) 1 → b ∈ Set.Icc (0:ℝ) 1 →
      |blend u a b - b| < ε := by
  refine ⟨1/ε,fun a b ha hb => (distance _ ha hb).trans_lt ?_⟩
  rw [div_lt_iff₀ (by positivity)]
  field_simp
  nlinarith [sq_nonneg (ε - 1/2)]

/-- t = 5 suffices regardless of what the input sector would report.
The spectral flag has output weight 25/26 for every unit input. -/
theorem stationary_violation (P : Game) (hp : 0 ≤ score P) :
    let Q := game 1 (1 / Real.sqrt 2) (1 / Real.sqrt 2)
    let R := gameMix (1/26) P Q
    7/4 < score R ∧ ¬ DefiniteOrder R := by
  have h : 7/4 < score (gameMix (1/26) P (game 1 (1 / Real.sqrt 2) (1 / Real.sqrt 2))) := by
    rw [score_mix, score_eq, OrderEcho.prediction]
    have h₂ := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
    have hp₂ : 0 < Real.sqrt 2 := by positivity
    have hinv : 1 / Real.sqrt 2 = Real.sqrt 2/2 := by
      rw [div_eq_iff hp₂.ne']
      nlinarith
    unfold mix
    rw [hinv]
    nlinarith [show 7/5 < Real.sqrt 2 by nlinarith]
  exact ⟨h,fun e => (definite_order e).not_gt h⟩

end ClockNetwork.OrderStatic
