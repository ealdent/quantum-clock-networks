import LapseFirstFlux

/-! # Only the shift and its scalar divergence need be integrable -/
noncomputable section
namespace ADM.LapseShell.First
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
open Torus TorusSpace Phase Quantum Dual MeasureTheory Finset
open scoped Real
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
set_option maxRecDepth 3500

open Cap (ν Cell sample UnitField)

def attenuate (a : UnitField) : UnitField where
  f y := a.f y * (2 - a.f y)
  meas := a.meas.mul (measurable_const.sub a.meas)
  pos := by filter_upwards [a.pos,a.one] with y h₀ h₁; nlinarith
  one := by filter_upwards with y; nlinarith [sq_nonneg (1 - a.f y)]

theorem weighted {g : Cell → ℝ} (h : Integrable g ν) (a : UnitField) :
    Integrable (fun y => g y * a.f y) ν ∧ size (fun y => g y * a.f y) ≤ size g := by
  have ha : ∀ᵐ y ∂ν, |g y * a.f y| ≤ |g y| := by
    filter_upwards [a.pos,a.one] with y hp he
    rw [abs_mul,abs_of_nonneg hp]
    exact mul_le_of_le_one_right (abs_nonneg _) he
  have hi := h.abs.mono' (h.aestronglyMeasurable.mul a.meas.aestronglyMeasurable)
    (ha.mono fun y hy => (Real.norm_eq_abs _).trans_le hy)
  exact ⟨hi,integral_mono_ae hi.abs h.abs ha⟩

/-- The scalar b is the weak divergence when it comes from a metric shift.
No differentiability assumption on the bounded volume reading a is used. -/
def Flow (a : UnitField) (T : R →ₗ[ℝ] ℝ) (X : Fin 3 → Cell → ℝ) (b : Cell → ℝ) :=
  (∀ i, Integrable (X i) ν) ∧ Integrable b ν ∧
    ∀ p, T p = -(∑ i, ∫ y, sample (chart.d i p) y * (X i y * a.f y) ∂ν) -
      ∫ y, sample p y * (b y * (attenuate a).f y) ∂ν

theorem Flow.bound {a : UnitField} {T : R →ₗ[ℝ] ℝ} {X : Fin 3 → Cell → ℝ} {b : Cell → ℝ}
    (h : Flow a T X b) {p : R} {B : ℝ} (hb : 0 ≤ B) (hp : FirstTest p B) :
    |T p| ≤ B * normBill X b := by
  have ht : Transport T (fun i y => X i y * a.f y) (fun y => b y * (attenuate a).f y) :=
    ⟨fun i => (weighted (h.1 i) a).1,(weighted h.2.1 _).1,h.2.2⟩
  exact (ht.bound hp).trans (mul_le_mul_of_nonneg_left
    (add_le_add (sum_le_sum fun i _ => (weighted (h.1 i) a).2)
      (weighted h.2.1 (attenuate a)).2) hb)

#print axioms weighted
#print axioms Flow.bound

end ADM.LapseShell.First
