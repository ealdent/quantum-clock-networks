import Formal.ClockApparatusProbes

/-!
The probes preserve every local expectation and stay at
the same total free energy even if the flag is arbitrary.
They need not themselves satisfy the comparison rules.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Apparatus
open Readout Resonance Register

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

open Offset

variable (A B : Family (ZMod d) X) (s : Bool) (v : Flag.Window d → ℂ)
theorem probe_mass : weight (probe A B s v) = weight v := by
  apply Complex.ofReal_injective
  rw [← dot_self,same,dot_self]

theorem probe_action (M : Operator (Flag.Window d)) :
    Flag.lift M X (probe A B s v) = probe A B s (M v) := by
  funext t
  rcases t with ⟨p,⟨a,b,c⟩,z,j⟩
  change M (Flag.part (probe A B s v) p a b z) (c,j) =
    Flag.part (probe A B s (M v)) p a b z (c,j)
  rw [blocks,blocks]
  split
  · rw [map_smul]
  rw [map_zero]

theorem probe_mean (M : Operator (Flag.Window d)) :
    mean (Flag.lift M X) (probe A B s v) = mean M v := by
  rw [mean,probe_action,same];rfl

def segment (c : Bool) := amp 2 • Offset.attach ((offsets A B).vec 0) (fun j => v (c,j))

theorem probe_row (p : Choice d) (l : Flags) :
    row (probe A B s v) p l =
      if selected s p l.1 l.2.1 then segment A B v l.2.2 else 0 := by
  funext t
  simp only [row,probe,segment]
  split
  · exact mul_assoc ..
  rfl

variable {G : Operator X} {δ : ℝ} (P : Pair G δ)
theorem probe_energy :
    Eigen (liftDevice (deviceEnergy G d)) (Register.total d δ)
      (probe (left P d) (right P d) s v) := by
  let u := probe (left P d) (right P d) s v
  funext t
  rcases t with ⟨p,l,z⟩
  change row (liftDevice _ u) p l z = ((Register.total d δ:ℂ) • row u p l) z
  rw [Offset.slice]
  unfold u
  rw [probe_row]
  split
  · unfold segment
    rw [map_smul]
    have e := energy_attach (comparison_energy P (0:ZMod d)) (fun j => v (l.2.2,j))
    unfold Register.comparison at e
    rw [show deviceEnergy G d (Offset.attach _ (fun j => v (l.2.2,j))) = _ from e,
      smul_comm]
  rw [map_zero,smul_zero]

end ClockNetwork.Apparatus
