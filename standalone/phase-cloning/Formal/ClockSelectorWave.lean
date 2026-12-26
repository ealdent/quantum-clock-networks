import Formal.ClockSelectorCoercive

/-!
Every amplitude profile lives in the same free energy sector.
Its full interacting excess is precisely the scaled path strain.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Selection
open Readout Resonance Register

variable {X : Type} [Fintype X] {m : ℕ}

variable {G : Operator X} {δ : ℝ} (P : Pair G δ) (a : ℝ) (w : Cut m → ℂ)

theorem path_free :
    Eigen (copies (independentOp G) (Fin m)) (total (m+1) δ) (path (cell P) w) := by
  refine constant_energy _ _ _ (fun k => ?_) _
  change Eigen _ ((m:ℝ)*(2+δ)) (tensor (fun i => (cell P).vec (before k i)))
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
    tensor_eigen (independentOp G) (fun i => (cell P).vec (before k i)) (fun _ => 2+δ)
      (fun i => cell_energy P (before k i))

def varying := (wire m X).symm (path (cell P) w)

theorem vary_wire : wire m X (varying P w) = path (cell P) w :=
  (wire m X).apply_symm_apply _

theorem vary_mass : weight (varying P w) = weight w := by
  rw [← wire_mass,vary_wire,track_unit]

theorem vary_energy : energy P a (varying P w) =
    total (m+1) δ * weight w + a * strain w := by
  rw [split,charge_eq,← wire_dot (varying P w),← rewire,vary_wire,
    eigen_energy _ _ _ (path_free P w),track_unit,exact_energy]

theorem vary_orth : dot (prepared P (m+1)) (varying P w) = 0 ↔ ∑ i, w i = 0 := by
  rw [← wire_dot,← same_clock,vary_wire,mean_iff,read_path]

end ClockNetwork.Selection
