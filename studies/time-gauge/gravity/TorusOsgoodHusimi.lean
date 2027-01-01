import TorusOsgoodCompact
import TorusAntiWickSquare

/-! # Expectations and squared errors on the actual infinite Fock representation -/
noncomputable section
namespace ADM.Quantum.Osgood
open Filter Set MeasureTheory
open scoped Topology
open Real (log exp)
variable {D C T A x y : ℝ}

open AntiWick (Fock)
open AntiWick.Infinite (analyze law resolution_sq operator operator_sub operator_norm
  operator_selfAdjoint operator_const diagonal diagonal_integrable operator_square)
open scoped InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 2500
set_option maxHeartbeats 720000
variable {κ : Type} [DecidableEq κ]

def husimi (v : Fock κ) (hv : ‖v‖ ≤ 1) : Law (κ → ℂ) where
  base := law κ
  weight z := ‖analyze κ v z‖^2
  nonneg _ := sq_nonneg _
  finite := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp _)
  mass := by rw [resolution_sq]; simpa using pow_le_pow_left₀ (norm_nonneg v) hv 2

theorem husimi_mass (v : Fock κ) (hv : ‖v‖ ≤ 1) : (husimi v hv).mean (fun _ => 1) = ‖v‖^2 := by
  simp only [Law.mean,husimi,one_mul,resolution_sq]

/-- A bounded real measurable symbol. Its bound need not be a uniform
constant across a family of symbols. -/
structure Probe (κ : Type) where
  value : (κ → ℂ) → ℝ
  measurable : Measurable value
  cap : ℝ
  bounded : ∀ z, |value z| ≤ cap

def Probe.op (F : Probe κ) : Fock κ →L[ℂ] Fock κ :=
  operator F.value F.measurable F.bounded

def Probe.expect (F : Probe κ) (v : Fock κ) := (⟪v,F.op v⟫_ℂ).re

theorem Probe.norm_le (F : Probe κ) : ‖F.op‖ ≤ F.cap :=
  operator_norm _ _ _

theorem Probe.symmetric (F : Probe κ) : IsSelfAdjoint F.op :=
  operator_selfAdjoint _ _ _

theorem Probe.mean (F : Probe κ) {v : Fock κ} (hv : ‖v‖ ≤ 1) :
    (husimi v hv).mean F.value = F.expect v := by
  rw [Probe.expect,Probe.op,AntiWick.Infinite.diagonal]
  rfl

theorem Probe.admissible (F : Probe κ) {v : Fock κ} (hv : ‖v‖ ≤ 1) :
    (husimi v hv).Admissible F.value := diagonal_integrable F.value F.measurable F.bounded v

theorem Probe.centered (F : Probe κ) (a : ℝ) {v : Fock κ} (hv : ‖v‖ ≤ 1) :
    ‖F.op v - (a:ℂ) • v‖^2 ≤ (husimi v hv).mean (fun z => |F.value z - a|^2) := by
  have h : ∀ z, |F.value z - (fun _ => a) z| ≤ F.cap + |a| :=
    fun z => (abs_sub _ _).trans (add_le_add_right (F.bounded z) _)
  have e := operator_sub F.value F.measurable F.bounded (fun _ => a) measurable_const
    (D:=|a|) (fun _ => le_rfl) h
  rw [Probe.op,← operator_const a v,← ContinuousLinearMap.sub_apply,e]
  exact operator_square _ _ _ _

theorem Probe.centered_admissible (F : Probe κ) (a : ℝ) {v : Fock κ} (hv : ‖v‖ ≤ 1) :
    (husimi v hv).Admissible (fun z => |F.value z - a|^2) := by
  have hm : Measurable (fun z => F.value z - a) := F.measurable.sub measurable_const
  have ha : Measurable (fun z => |F.value z - a|) := continuous_abs.measurable.comp hm
  apply Law.bounded _ (ha.pow_const 2) (b:=(F.cap+|a|)^2)
  intro z
  rw [abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans
    (add_le_add_right (F.bounded z) _)) _

#print axioms husimi_mass
#print axioms Probe.mean
#print axioms Probe.centered
#print axioms Probe.centered_admissible
end ADM.Quantum.Osgood
