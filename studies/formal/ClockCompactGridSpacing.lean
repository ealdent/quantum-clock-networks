import Formal.ClockCompactGridShort

/-!
Use a grid of K times the number of available choices per coordinate. Every offset is nonnegative and strictly below one over K.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.CompactGrid
open Readout Resonance Register Offset Apparatus Grouped

open BandDetune BandClock OrbitRead CircuitRead Batch BinaryStates BinarySign EnergyShell Selection Witness
open ToneRead (spin signed)
open scoped ComplexConjugate Kronecker
variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J]
variable {r d n : ℕ} {i j : Fin d} {s t : ℝ} {f e : Bool}
variable {x y : Site d} {k l : Fin r}
variable {m c b K : ℕ}
variable {A B G : Fin d → ℝ} {δ η β : ℝ}
variable {F : Z → ℝ} {ρ : Mat Z}

variable {L D : ℕ} {o z : Fin d} {w : Fin d → ℕ}

variable {X Y : I → Fin d}


def size (d r K : ℕ) := K * (d^(2*r)+1)

theorem positive (d r : ℕ) (p : 0 < K) : 0 < size d r K :=
  Nat.mul_pos p (Nat.succ_pos _)

theorem step (p : 0 < K) (b : ∀ i, w i ≤ d^(2*r)) (o z i : Fin d) :
    level (size d r K) o z w i - i.val ∈ Set.Ico (0:ℝ) (1/(K:ℝ)) := by
  have h : (0:ℝ) < K := by exact_mod_cast p
  have u : (0:ℝ) < size d r K := by exact_mod_cast positive d r p
  rw [level,add_sub_cancel_left]
  split
  · refine ⟨by positivity,(div_lt_div_iff₀ u h).mpr ?_⟩
    rw [one_mul,mul_comm]
    exact_mod_cast (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_of_le (b i)) p)
  exact ⟨le_rfl,by positivity⟩

theorem ladder (p : 0 < K) (b : ∀ i, w i ≤ d^(2*r))
    (c : o.val = 0) (e : z.val+1 = d) :
    let A := level (size d r K) o z w
    Ladder A (fun i => (d:ℝ)-1-A i) (1/K) := by
  have l := step p b o z
  have h : (1:ℝ)/K ≤ 1 := (div_le_iff₀ (by positivity : (0:ℝ) < K)).mpr
    (by rw [one_mul];exact_mod_cast p)
  have g : StrictMono (level (size d r K) o z w) := by
    intro i j u
    have a : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from u)
    linarith only [(l i).2,(l j).1,h,a]
  apply BandDetune.complement g c e (by simp [level,inner,c]) (by simp [level,inner])
  intro i
  rw [abs_of_nonneg (l i).1]
  exact (l i).2

end ClockNetwork.CompactGrid
