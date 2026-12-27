import Formal.ClockLotFrameMixture

/-!
Minimize the sum of Frobenius norms over common mixtures. A midpoint can increase none of the ticket norms, so at a minimum every ticket is invariant under the common group.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LotFrame
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open BinarySign (op mat)
open UnitaryAverage (BasisChange Actions Fixed mixes)
open CycleProbe (changeBasis)
open ShellSign (Allowed)
open OddFlip (clock qubit)
open PortPoly (Lab Wins)
open BlindFrame (repeatOn)
open BlindStep (Pattern width)
open UnitaryClock (total)
open scoped Matrix ComplexConjugate Real Matrix.Norms.Frobenius
variable {I J : Type} [Fintype I] [Fintype J] {L : J → Pattern}
variable {U V W : Mat Lab} {p t a : ℝ} {d : I → ℝ}
variable {A B : Bank L}

def size (L : J → Pattern) (A : Bank L) := ∑ j, ‖A j‖

omit [Fintype J] in
theorem mid (g : Allowed (total clock) W) (A : Bank L) (j : J) :
    ‖((1/2:ℝ) • A + (1/2:ℝ) • act L W A) j‖ ≤ ‖A j‖ := by
  simp only [Pi.add_apply,Pi.smul_apply]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2),norm g]
  linarith

local instance (priority := 2600) : DecidableEq (I → Lab) := fun x y => Classical.propDecidable (x=y)

theorem fixed (L : J → Pattern) (A : Bank L) :
    ∃ B ∈ hull L A, ∀ j, Fixed (BlindFrame.group (L j).Ports) (B j) := by
  have c : Continuous (size L) := continuous_finset_sum _ (fun j _ => (continuous_apply j).norm)
  obtain ⟨B,b,m⟩ := (compact L A).exists_isMinOn ⟨A,self L A⟩ c.continuousOn
  refine ⟨B,b,fun j => ?_⟩
  rintro _ ⟨W,g,rfl⟩
  have h := (convex_convexHull ℝ (orbit L A)).closure b (stays g b)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have v : ∀ i ∈ univ, ‖((1/2:ℝ) • B + (1/2:ℝ) • act L W B) i‖ ≤ ‖B i‖ :=
    fun i _ => mid g B i
  have a := (sum_eq_sum_iff_of_le v).mp (le_antisymm (sum_le_sum v) (m h)) j (mem_univ j)
  have e := UnitaryAverage.strict (norm g B j) a.ge
  let T := repeatOn (L j).Ports W
  change B j = changeBasis T (B j) at e
  have w : Tᴴ*T = 1 := BlindFrame.preserves (L j).Ports g.1
  change T * B j = B j * T
  conv_rhs => lhs;rw [e]
  rw [changeBasis,Matrix.mul_assoc (T * B j),w,mul_one]

end ClockNetwork.LotFrame
