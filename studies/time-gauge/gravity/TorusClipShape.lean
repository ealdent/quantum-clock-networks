import TorusClipRadial

/-! # Clip position and momentum separately, respecting the two standing quadratures -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site)
open TensorForm (Index)
open LatticeAtlas (Sequence envelope loss lighter site)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1200000

variable {s c a : ℝ} {d : State} {u : Atlas s c}

abbrev Plane := Fin 2 → ℝ
abbrev Slots := TorusModuli.Hom × (Site → Plane)

def sqLength (v : Plane) := (v 0)^2 + (v 1)^2
def single (a x : ℝ) := radial a (x^2) x
def pair (a : ℝ) (v : Plane) : Plane := fun i => radial a (sqLength v) (v i)

theorem single_le (ha : 0 < a) (x : ℝ) : |single a x| ≤ a := cap ha le_rfl

theorem pair_length (ha : 0 < a) (v : Plane) : sqLength (pair a v) ≤ a^2 := by
  rw [show sqLength (pair a v) = factor (sqLength v/a^2)^2 * sqLength v by
    simp only [sqLength,pair,radial,mul_pow,mul_add]]
  exact radial_le ha

theorem pair_le (ha : 0 < a) (v : Plane) (i : Fin 2) : |pair a v i| ≤ a := by
  refine cap ha ?_
  fin_cases i <;> simp [sqLength] <;> positivity

theorem single_cont (a : ℝ) : Continuous (single a) := by
  unfold single radial
  exact (factor_smooth.continuous.comp (by fun_prop :
    Continuous (fun x : ℝ => x^2/a^2))).mul continuous_id

theorem pair_cont (a : ℝ) : Continuous (pair a) := by
  refine continuous_pi fun i => ?_
  change Continuous (fun v : Plane => _ * v i)
  exact (factor_smooth.continuous.comp (by unfold sqLength; fun_prop :
    Continuous (fun v : Plane => sqLength v/a^2))).mul (continuous_apply i)

@[simp] theorem single_zero (a : ℝ) : single a 0 = 0 := mul_zero _
@[simp] theorem pair_zero (a : ℝ) : pair a 0 = 0 := funext fun _ => mul_zero _

#print axioms pair_length
#print axioms pair_le
#print axioms pair_cont

end ADM.Quantum.TorusAtlas.Clip
