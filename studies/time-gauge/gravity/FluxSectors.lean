import HelicityTime
import PeriodicSpace
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! A topological obstruction and its converse. A scalar reading of the
electric fields alone, with the specified absolute normalization for
every lapse, exists on an entire flux sector exactly in the singular
case for its matrix of periods. The determinant in that test concerns
three *global* fluxes. The pointwise geometry can still be nonsingular. -/
noncomputable section
open Electric FieldTest Matrix
namespace TorusSpace

set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 500000

abbrev Periods := Matrix (Fin 3) (Fin 3) ℝ
def integral : chart.Integral := ⟨avg, stokes⟩

def scalar (t : ℝ) := algebraMap ℝ R t
@[simp] theorem eval_scalar (t : ℝ) (x : Point) : eval x (scalar t) = t := rfl
@[simp] theorem d_scalar (i : Fin 3) (t : ℝ) : chart.d i (scalar t) = 0 :=
  (chart.d i).map_algebraMap t

@[simp] theorem avg_scalar (t : ℝ) : avg (scalar t) = t := by
  rw [show scalar t = t • (1 : R) from (Algebra.algebraMap_eq_smul_one t), map_smul, avg_one,
    smul_eq_mul, mul_one]

def uniform (w : Point) : chart.Flux :=
  ⟨fun a => scalar (w a), by change chart.div _ = 0; simp [Electric.Chart.div]⟩

def ground (B : Periods) : chart.Triad :=
  (uniform (fun i => B i 0), uniform (fun i => B i 1), uniform (fun i => B i 2))

/-- Adding the curl of any periodic potential preserves a flux sector. -/
def sector (B : Periods) : Set chart.Triad := {e | chart.ExactFrame (e - ground B)}

theorem ground_mem (B : Periods) : ground B ∈ sector B := by
  change chart.ExactFrame (ground B - ground B)
  erw [sub_self (ground B)]
  have h : chart.Exact 0 := (LinearMap.range chart.rot).zero_mem
  exact ⟨h, h, h⟩

theorem sector_line (B : Periods) {e b : chart.Triad}
    (he : e ∈ sector B) (hb : chart.ExactFrame b) (t : ℝ) : e + t • b ∈ sector B := by
  change chart.ExactFrame (e - ground B) at he
  change chart.ExactFrame (e + t • b - ground B)
  erw [add_sub_right_comm e (t • b) (ground B)]
  exact he.add (hb.smul t)

theorem ground_det (B : Periods) : chart.det (ground B) = scalar B.det := by
  apply eval_ext
  intro x
  simp [Electric.Chart.det, ground, uniform, triple, dot, cross, Matrix.det_fin_three]
  ring

theorem ground_rate (B : Periods) : integral.rate 1 (ground B) = B.det := by
  change avg (1 * chart.det (ground B)) = B.det
  rw [one_mul, ground_det, avg_scalar]

theorem uniform_frozen (a b : Point) : chart.twist 1 (uniform a) (uniform b) = 0 := by
  apply Subtype.ext
  rw [chart.twist_apply]
  funext i
  simp [Electric.Chart.br, Electric.Chart.dir, uniform]

/-- A spatially constant field is a fixed point for unit lapse. -/
theorem ground_frozen (B : Periods) : (chart.normal 1).ev (ground B) = 0 := by
  rw [chart.normal_ev]
  simp [ground, uniform_frozen]

theorem necessary {s : Set chart.Triad} {T : chart.Triad → ℝ} (clock : integral.VolumeClock s T)
    (B : Periods) (h : ground B ∈ s) : B.det = 0 := by
  have hT := (clock _ h).1 1
  rw [ground_rate] at hT
  simp only [ground_frozen, smul_zero, add_zero] at hT
  exact hT.unique (hasDerivAt_const (0 : ℝ) (T (ground B)))

theorem ground_mix (B : Periods) (u : Point) (h : B *ᵥ u = 0) :
    chart.mix u (ground B) = 0 := by
  apply Subtype.ext
  funext i
  apply eval_ext
  intro x
  change eval x (u 0 • scalar (B i 0) + u 1 • scalar (B i 1) + u 2 • scalar (B i 2)) =
    eval x 0
  have he := congrFun h i
  simp only [mulVec, dotProduct, Fin.sum_univ_three, Pi.zero_apply] at he
  simpa only [map_add, map_zero, map_smul, eval_scalar, smul_eq_mul, mul_comm] using he

theorem exact_mix {B : Periods} {u : Point} (hu : B *ᵥ u = 0) {e : chart.Triad}
    (he : e ∈ sector B) : chart.Exact (chart.mix u e) := by
  change chart.ExactFrame (e - ground B) at he
  have h := he.mix u
  erw [map_sub (chart.mix u) e (ground B), ground_mix B u hu, sub_zero] at h
  exact h

theorem unit_kernel {B : Periods} (hB : B.det = 0) :
    ∃ u : Point, dot u u = 1 ∧ B *ᵥ u = 0 := by
  obtain ⟨v, hv, hb⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hB
  have pos : 0 < dot v v := by
    by_contra! h
    have hz (i : Fin 3) : v i = 0 := by
      unfold dot at h
      fin_cases i <;> dsimp <;>
        nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
    exact hv (funext hz)
  refine ⟨(Real.sqrt (dot v v))⁻¹ • v, ?_, by rw [mulVec_smul, hb, smul_zero]⟩
  rw [dot_scale, show dot v ((Real.sqrt (dot v v))⁻¹ • v) =
      (Real.sqrt (dot v v))⁻¹ * dot v v by simp [dot]; ring]
  have ne := (Real.sqrt_pos.mpr pos).ne'
  field_simp
  rw [Real.sq_sqrt pos.le]

/-- Necessary and sufficient for a single reading on this entire sector.
Necessity does not restrict the functional form of a candidate reading.
Sufficiency exhibits a quadratic functional of the fields. -/
theorem sector_iff (B : Periods) :
    (∃ T : chart.Triad → ℝ, integral.VolumeClock (sector B) T) ↔ B.det = 0 := by
  constructor
  · rintro ⟨T, hT⟩
    exact necessary hT B (ground_mem B)
  · intro hB
    obtain ⟨u, hu, h⟩ := unit_kernel hB
    exact ⟨_, integral.volume_clock u hu (fun _ he => exact_mix h he)⟩

#print axioms sector_line
#print axioms ground_rate
#print axioms ground_frozen
#print axioms necessary
#print axioms exact_mix
#print axioms sector_iff
end TorusSpace
