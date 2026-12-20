import Formal.ClockCloningCenterShift

/-!
All three constraints are lower bounds. The first is deliberately vacuous at zero slope. Success is allowed to vary with phase.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Cloning
open Readout Resonance Register Witness

open scoped ComplexConjugate
variable {d : ℕ} [NeZero d] {a : ℝ}
variable {J : Type} [Fintype J]

namespace Unique

open Operational

def Line (F : J → Matrix3 d) (a : ℝ) :=
  ∀ r s, (packet (F r) s).Equality a

structure Optimal (F : J → Matrix3 d) (a : ℝ) : Prop where
  contract : Contractive F
  local_score : a * accuracy d a ≤ a * localFidelity F
  joint_score : optimum d a ≤ jointFidelity F
  probability : Cloning.success d a ≤ acceptance F

theorem example_map (h : 0 ≤ a) : Optimal (place d a) a :=
  ⟨Cloning.contract h,by rw [placed_local h],(placed_joint h).ge,(placed_acceptance h).ge⟩

variable {F : J → Matrix3 d}

theorem from_scores (h : 0 ≤ a) (t : 0 < acceptance F)
    (v : a * accuracy d a ≤ a * localFidelity F) (w : optimum d a ≤ jointFidelity F) :
    Line F a := by
  rw [local_eq] at v
  rw [joint_eq] at w
  have m := pos F t
  have z := Ensemble.tangent _ h m v
  rw [← optimal_score h] at z
  have t := Ensemble.dp d
  rw [Ensemble.jointScore,le_div_iff₀ (by positivity),mul_comm] at w
  have k : Ensemble.both (pieces F) = ∑ j, (pieces F j).adjusted a * totalPrice d a :=
    le_antisymm (sum_le_sum fun _ _ => Piece.support _ h) (z.trans w)
  exact fun r s =>
    (sum_eq_sum_iff_of_le (fun i _ => (pieces F i).support h)).mp k (r,s) (mem_univ _)

theorem on_line (h : 0 ≤ a) (e : Optimal F a) : Line F a :=
  from_scores h ((success_pos h).trans_le e.probability) e.local_score e.joint_score

omit [Fintype J] in
theorem necessary {s : Shift d} (h : 0 ≤ a) (e : Line F a) (r : J)
    (t : (packet (F r) s).drift a ≠ 0) : s = shiftAt d false ∨ s = shiftAt d true :=
  centered ((packet (F r) s).maximal h (e r s) t)

omit [Fintype J] in
theorem specified (h : 0 ≤ a) (e : Line F a) (r : J) (i j k : ZMod d) :
    F r i j k = (packet (F r) (label i j k)).drift a * (perEntry a (i-j):ℂ) := by
  let s := label i j k
  have u : label i (i-(i-j)) ((i-j)+residue s) = s := by
    rw [sub_sub_cancel,← second_unique (show label i j k = s from rfl)]
  have g := (packet (F r) s).rigid h (e r s) (i-j) i
  rw [if_pos (show i ∈ (packet (F r) s).group (i-j) from one_group s _ _ u)] at g
  rw [← show (packet (F r) s).z (i-j) i =
    (packet (F r) (label i j k)).drift a * (perEntry a (i-j):ℂ) from g]
  change _ = cut (F r) s _ _ _
  rw [cut,if_pos u,sub_sub_cancel,← second_unique (show label i j k = s from rfl)]

end Unique

end ClockNetwork.Cloning
