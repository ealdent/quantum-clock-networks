import HorizontalGaugeLaw

/-! # Agreement of the measured formula with the smooth ADM expression

This does not identify the smooth support with the rough support.
The equations are formulas of the same two positive continuous fields.
On smooth fields they compute the actual prescribed ADM commutator. -/
noncomputable section
namespace ADM.MovingGauge.Horizontal
open Filter
open scoped Topology InnerProductSpace Matrix
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 180000
open MeasureTheory Angular Tail
namespace Kinetic
namespace Bounded
open Quantum Quantum.Forced TorusSpace Wheeler Quantum.HJ
set_option maxHeartbeats 1050000
set_option synthInstance.maxSize 2048


def Realizes (s : Smoothing) (ρ : ℕ → V → R) :=
  ∀ k y (g : R), s.mean k y (fun x => eval x g) = TorusSpace.avg (ρ k y * g)

variable {s : Smoothing} {ρ : ℕ → V → R} (h : Realizes s ρ)
  (z : Q) (i : I) (k : ℕ)

theorem letters (t : Kind) (x : V) :
    valueAt (vol z x) (F z i x) t = eval x (region.read z (label i t)) ∧
    rateAt (vol z x) (F z i x) t = eval x (region.velocity z (label i t) (push z i)) := by
  change _ = atQ z x (label i t) ∧ _ = dotQ z x (push z i) (label i t)
  rw [point_value,point_rate]
  cases t <;> exact ⟨rfl,rfl⟩

include h in
theorem Realizes.marks :
    s.measure k (vol z) (F z i) = readout z i (ρ k) := by
  funext t
  unfold Smoothing.measure
  simp_rw [(letters z i t.1 _).1]
  rw [h]
  change _ = TorusSpace.avg (region.read z _)
  rw [map_mul (region.read z),Region.read_const]

include h in
theorem Realizes.rates :
    s.velocity k (vol z) (F z i) = response z i (ρ k) := by
  funext t
  unfold Smoothing.velocity
  simp_rw [(letters z i t.1 _).2]
  exact h _ _ _

include h in
theorem Realizes.waves (u : Interaction) (Λ : ℝ) (P : Expr) (ψ : Wave) :
    (P.action i (ρ k) ψ).val z =
      (P.value (s.measure k (vol z) (F z i)):ℂ) * ψ.val z ∧
    (br (drive u Λ i) (P.action i (ρ k)) ψ).val z =
      (-2:ℂ) * (P.rate (s.measure k (vol z) (F z i))
        (s.velocity k (vol z) (F z i)):ℂ) * ψ.val z := by
  rw [h.marks z i k,h.rates z i k]
  exact ⟨P.measurement i (ρ k) z ψ,P.double u Λ i (ρ k) z ψ⟩

#print axioms Realizes.marks
#print axioms Realizes.rates
#print axioms Realizes.waves
end Bounded
end Kinetic
end ADM.MovingGauge.Horizontal
