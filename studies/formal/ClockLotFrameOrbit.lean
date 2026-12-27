import Formal.ClockBlindCostExact

/-!
Collect the detector matrices of all tickets in a single vector space. A physical frame acts on every ticket at once, even when the number or arrangement of ports differs.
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

abbrev Bank (L : J → Pattern) := ∀ j, Mat ((L j).Ports → Lab)

def act (L : J → Pattern) (W : Mat Lab) : Bank L →ₗ[ℝ] Bank L where
  toFun A j := changeBasis (repeatOn (L j).Ports W) (A j)
  map_add' A B := by
    funext j
    simp only [Pi.add_apply,changeBasis,mul_add,add_mul]
  map_smul' c A := by
    funext j
    simp only [Pi.smul_apply,changeBasis,Matrix.mul_smul,Matrix.smul_mul]
    rfl

variable {A B : Bank L}

def orbit (L : J → Pattern) (A : Bank L) :=
  (fun W => act L W A) '' {W | Allowed (total clock) W}

def hull (L : J → Pattern) (A : Bank L) := closure (convexHull ℝ (orbit L A))

omit [Fintype J] in
theorem continuous (L : J → Pattern) (A : Bank L) : Continuous (fun W => act L W A) := by
  refine continuous_pi (fun j => ?_)
  have p : Continuous (repeatOn (L j).Ports (X:=Lab)) :=
    continuous_matrix (fun x y => continuous_finset_prod _ fun i _ =>
      continuous_id.matrix_elem (x i) (y i))
  exact (p.mul continuous_const).mul p.matrix_conjTranspose

omit [Fintype J] in
theorem norm (g : Allowed (total clock) W) (A : Bank L) (j : J) :
    ‖act L W A j‖ = ‖A j‖ := UnitaryAverage.iso (BlindFrame.preserves _ g.1) _

theorem compact (L : J → Pattern) (A : Bank L) : IsCompact (hull L A) := by
  apply (isCompact_closedBall (0 : Bank L) ‖A‖).of_isClosed_subset isClosed_closure
  apply closure_minimal _ Metric.isClosed_closedBall
  apply convexHull_min _ (convex_closedBall _ _)
  rintro _ ⟨W,h,rfl⟩
  rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg (norm_nonneg A)]
  exact fun j => (norm h A j).le.trans (norm_le_pi_norm A j)

end ClockNetwork.LotFrame
