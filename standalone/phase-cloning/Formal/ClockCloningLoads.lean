import Formal.ClockCloningCenters
import Formal.ClockCloningRigidity

/-!
The total squared amplitude and the load on the two central input
levels have a fixed ratio for every component attaining the bound.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Cloning
open Readout Resonance Register Witness

open scoped ComplexConjugate
variable {d : ℕ} [NeZero d] {a : ℝ}

def volume (d : ℕ) [NeZero d] (a : ℝ) :=
  ∑ q : ZMod d, (Witness.count q:ℝ)*(perEntry a q)^2
def peak (d : ℕ) [NeZero d] (a : ℝ) :=
  ∑ q : ZMod d, copies q * (perEntry a q)^2
def success (d : ℕ) [NeZero d] (a : ℝ) := 2 * volume d a / peak d a / d

theorem peak_pos (h : 0 ≤ a) : 0 < peak d a := by
  apply sum_pos _ univ_nonempty
  intro q _
  exact mul_pos (by unfold copies; split <;> norm_num) (pow_pos (entry_pos h q) _)

theorem volume_pos (h : 0 ≤ a) : 0 < volume d a :=
  sum_pos (fun q _ => mul_pos (Nat.cast_pos.mpr (count_pos q)) (pow_pos (entry_pos h q) _))
    univ_nonempty

def hit (G : Finset (ZMod d)) (i : ZMod d) : ℝ := if i ∈ G then 1 else 0

namespace Piece
variable (A : Piece d)
def scale (a : ℝ) := Complex.normSq (A.drift a)

theorem cell (h : 0 ≤ a) (e : A.Equality a) (q i : ZMod d) :
    Complex.normSq (A.z q i) = hit (A.group q) i * A.scale a * (perEntry a q)^2 := by
  rw [A.rigid h e q,hit,scale]
  split <;> simp [Complex.normSq_ofReal,pow_two]

theorem row_value (h : 0 ≤ a) (e : A.Equality a) (q : ZMod d) :
    weight (A.z q) = A.scale a * ((Witness.count q:ℝ) * (perEntry a q)^2) := by
  rw [← A.row_mass]
  simp only [A.cell h e,hit]
  rw [sum_congr rfl (g:=fun _ => (1:ℝ) * A.scale a * (perEntry a q)^2)
    (fun i g => by rw [if_pos g]),sum_const,nsmul_eq_mul]
  by_cases g : A.drift a = 0
  · simp [scale,g]
  rw [A.maximal h e g]
  ring

theorem full (h : 0 ≤ a) (e : A.Equality a) :
    A.mass = A.scale a * volume d a := by
  simp only [mass,volume,A.row_value h e,mul_sum]

theorem central_load (h : 0 ≤ a) (e : A.Equality a) :
    A.load (center d) + A.load (upper d) = A.scale a * peak d a := by
  rw [load,load,← sum_add_distrib,peak,mul_sum]
  apply sum_congr rfl
  intro q _
  rw [A.cell h e,A.cell h e,← add_mul,← add_mul]
  by_cases g : A.drift a = 0
  · simp [scale,g]
  rw [hit,hit,central q _ (A.side q) (A.maximal h e g q)]
  ring

theorem ratio (h : 0 ≤ a) (e : A.Equality a) :
    A.mass * peak d a = (A.load (center d) + A.load (upper d)) * volume d a := by
  rw [A.full h e,A.central_load h e]
  ring
end Piece

end ClockNetwork.Cloning
