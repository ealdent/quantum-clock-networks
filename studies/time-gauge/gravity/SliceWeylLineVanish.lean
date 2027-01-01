import SliceWeylLineSupport
import SliceWeylLineAverage

/-! # The exact line obstruction for arbitrary bounded measurements -/
noncomputable section
namespace ADM.Slice.Tidal.Fock.Line
open Filter MeasureTheory WaveSharp
open Quantum.AntiWick.Infinite (neutral)
open scoped Real Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 3000

theorem off_gap {freq : ℝ}
    (hgap : ∀ μ ν : Occ, charge μ = 0 → charge ν = 0 → total ν - total μ ≠ freq)
    (A : Pair.Op Space) {x y : Space} (hx : toAmbient x ∈ neutral)
    (hy : toAmbient y ∈ neutral) :
    Tendsto (coefficient freq A x y) atTop (𝓝 0) := by
  refine pass (fun u => coefficient freq A u y) (fun u v T => add_left freq A u v y T)
    (C:= ‖A‖*‖y‖) (fun u T => (bound freq A u y T).trans (le_of_eq (by ring)))
    (component_sum x) (fun μ => ?_)
  refine pass (coefficient freq A (component x μ)) (add_right freq A (component x μ))
    (bound freq A (component x μ)) (component_sum y) (fun ν => ?_)
  by_cases hm : charge μ = 0
  · by_cases hn : charge ν = 0
    · have ha : freq + total μ - total ν ≠ 0 :=
        fun h => hgap μ ν hm hn (by linarith)
      exact (oscillation_limit ha ⟪component x μ,A (component y ν)⟫_ℂ).congr
        fun T => (eigen_formula (component_flow x μ) (component_flow y ν) freq A T).symm
    · rw [charged_zero hy hn]
      exact (tendsto_const_nhds (x := (0:ℂ))).congr fun T => by simp [coefficient]
  · rw [charged_zero hx hm]
    exact (tendsto_const_nhds (x := (0:ℂ))).congr fun T => by simp [coefficient]

theorem vanish {r : ℚ} (hr : ¬∃ m : ℤ, r = 2*(m:ℚ))
    (A : Pair.Op Space) {x y : Space} (hx : toAmbient x ∈ neutral)
    (hy : toAmbient y ∈ neutral) :
    Tendsto (coefficient (r:ℝ) A x y) atTop (𝓝 0) :=
  off_gap (fun _ _ hm hn h => hr (Parity.rational_gap hn hm h)) A hx hy

theorem unit (A : Pair.Op Space) {x y : Space} (hx : toAmbient x ∈ neutral)
    (hy : toAmbient y ∈ neutral) :
    Tendsto (coefficient 1 A x y) atTop (𝓝 0) :=
  off_gap (fun _ _ hm hn => Parity.gap_ne_one hn hm) A hx hy

theorem neg_unit (A : Pair.Op Space) {x y : Space} (hx : toAmbient x ∈ neutral)
    (hy : toAmbient y ∈ neutral) :
    Tendsto (coefficient (-1) A x y) atTop (𝓝 0) :=
  off_gap (fun _ _ hm hn h => Parity.gap_ne_one hm hn (by linarith)) A hx hy

#print axioms off_gap
#print axioms vanish
#print axioms unit
#print axioms neg_unit
end ADM.Slice.Tidal.Fock.Line
