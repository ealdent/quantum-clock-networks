import ClockFlow.Envelope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-! Angle budget as an easy certificate of all pole exclusions. -/
noncomputable section
namespace ClockFlow.Envelope
open Finset Real
variable {P : Type*} {r : P → ℝ}

def angle (r : P → ℝ) (s : Finset P) := ∑ i ∈ s, arctan (r i)

theorem wave_angle (r : P → ℝ) (s : Finset P) :
    ∃ m : ℝ, 0 < m ∧ (wave r s).re = m * cos (angle r s) ∧
    (wave r s).im = m * sin (angle r s) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by norm_num [wave, angle]⟩
  | @insert i s ne ih =>
    obtain ⟨m,pm,a,b⟩ := ih
    have v : 0 < √(1+(r i)^2) := by positivity
    refine ⟨m * √(1+(r i)^2),mul_pos pm v,?_⟩
    have e : wave r (insert i s) = (1 + Complex.I*r i)*wave r s := prod_insert ne
    have f : angle r (insert i s) = arctan (r i) + angle r s := sum_insert ne
    rw [e,f]
    simp [a,b,cos_add,sin_add,sin_arctan,cos_arctan]
    constructor <;> field_simp
    ring

theorem cosine_pos {a : ℝ} (p : 0 ≤ a) (q : a < π/2) : 0 < cos a :=
  cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],q⟩

theorem sine_pos {a : ℝ} (p : 0 < a) (q : a < π/2) : 0 < sin a :=
  sin_pos_of_pos_of_lt_pi p (by linarith [pi_pos])

theorem angle_mono (hr : ∀ i, 0 < r i) {s t : Finset P} (h : s ⊆ t) :
    angle r s ≤ angle r t :=
  sum_le_sum_of_subset_of_nonneg h fun i _ _ => (arctan_pos.mpr (hr i)).le

theorem angle_nonneg (hr : ∀ i, 0 < r i) (s : Finset P) : 0 ≤ angle r s :=
  sum_nonneg fun i _ => (arctan_pos.mpr (hr i)).le

theorem angle_pos (hr : ∀ i, 0 < r i) {s : Finset P} (ne : s.Nonempty) : 0 < angle r s :=
  sum_pos (fun i _ => arctan_pos.mpr (hr i)) ne

structure Budget [Fintype P] (r : P → ℝ) : Prop where
  pos : ∀ i, 0 < r i
  small : angle r univ < π/2

variable [Fintype P]

theorem Budget.small_on (h : Budget r) (s : Finset P) : angle r s < π/2 :=
  lt_of_le_of_lt (angle_mono h.pos (subset_univ s)) h.small

theorem Budget.cos (h : Budget r) (s : Finset P) : 0 < cos (angle r s) :=
  cosine_pos (angle_nonneg h.pos s) (h.small_on s)

theorem Budget.safe (h : Budget r) : Safe r := by
  refine ⟨h.pos, fun s => ?_⟩
  obtain ⟨m,p,e,-⟩ := wave_angle r s
  rw [e]
  exact mul_pos p (h.cos s)

omit [Fintype P] in
theorem tangent_limit (s : Finset P) : limit r s = tan (angle r s) := by
  obtain ⟨m,p,e,f⟩ := wave_angle r s
  rw [limit,e,f,tan_eq_sin_div_cos,mul_div_mul_left _ _ p.ne']

end ClockFlow.Envelope
