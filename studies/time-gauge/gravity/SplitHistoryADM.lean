import SplitHistoryRead
import SplitDevice
import SplitCap

/-! # State-independent clocks for the finite ADM normal -/
noncomputable section
namespace ADM.Split.Clock
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open scoped InnerProductSpace ComplexConjugate
open Moment (CellPoly speed variance)
open Finite (Space embed generator U normalCut realizes)
variable {f : R} {x : Space}
abbrev ClockAt (f : R) (j : ℕ) := Device (generator embed f j)

theorem cut_symmetric (f : R) (j : ℕ) : (generator embed f j).toLinearMap.IsSymmetric :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (Finite.generator_self realizes f j)

theorem cut_dynamics (f : R) (j : ℕ) :
    Dynamics (generator embed f j) (U f 0 j) where
  law := Finite.unitary f 0 j
  derivative x := by
    simpa only [Pi.zero_apply,Complex.ofReal_zero,zero_smul,sub_zero] using
      Finite.derivative embed f 0 j x

theorem clock_exists (f : R) (j : ℕ) : Nonempty (ClockAt f j) :=
  device_nonempty (Finite.generator_self realizes f j) (Finite.generator_finite realizes f j)

def apparatus (f : R) (j : ℕ) : ClockAt f j := Classical.choice (clock_exists f j)

variable (D : ∀ j, ClockAt f j)

/-- A fixed linear encoding for an entire gravity space at each cutoff. -/
theorem history (x : ℕ → Space) :
    Joint embed (normalCut f) (fun j => (D j).encode (x j))
      (fun j u => (D j).signed (slice ((D j).encode (x j)) (embed u))) (fun _ => 0) where
  symmetric j _ _ := (D j).signed_symmetric _ _
  eqn j u := by
    rw [← Finite.generator_test realizes,(D j).intertwines (cut_symmetric f j),sub_self]
    refine lp.ext (funext fun i => ?_)
    simp [slice_apply]

theorem reduced (hf : f ≠ 0) {z w : ℕ → Space} {y : Space}
    (hz : ∀ j, ‖z j‖ ≤ 1) (hw : Tendsto w atTop (𝓝 y)) :
    Tendsto (fun j => ‖slice ((D j).encode (z j)) (w j)‖) atTop (𝓝 0) :=
  finite_joint hf realizes (fun j => by
    rw [(D j).iso_norm (cut_symmetric f j)]
    exact hz j) (history D z) (by simp) hw

theorem purity (hf : f ≠ 0) (hx : ‖x‖ = 1) :
    Tendsto (fun j => ∑ i, (‖(D j).P i x‖^2)^2) atTop (𝓝 0) := by
  have ht := reduced D hf (z:=fun _ => x) (fun _ => hx.le) (tendsto_const_nhds (x:=x))
  simpa only [fun j => (D j).participation (cut_symmetric f j) x,zero_pow (by decide : (2:ℕ) ≠ 0)]
    using ht.pow 2

#print axioms cut_symmetric
#print axioms cut_dynamics
#print axioms clock_exists
#print axioms apparatus
#print axioms history
#print axioms reduced
#print axioms purity

end ADM.Split.Clock
