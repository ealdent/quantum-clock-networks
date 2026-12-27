import Formal.ClockCompactGridAvoid

/-!
Two words of the same length cannot have both the same energy and the same interior counts unless the endpoint counts agree too.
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


def diff (X Y : I → Fin d) (i : Fin d) : ℝ :=
  (PhaseDrift.counts X i : ℝ) - PhaseDrift.counts Y i

theorem weighted (A : Fin d → ℝ) (X : I → Fin d) :
    PhaseDrift.frequency A X = ∑ i, (PhaseDrift.counts X i : ℝ)*A i := by
  rw [← PhaseDrift.sum_counts]
  simp only [Rat.smul_def,Rat.cast_natCast]

theorem subtract (A : Fin d → ℝ) (X Y : I → Fin d) :
    PhaseDrift.frequency A X - PhaseDrift.frequency A Y = ∑ i, diff X Y i*A i := by
  simp only [weighted,diff,sub_mul,sum_sub_distrib]

theorem total (X Y : I → Fin d) : ∑ i, diff X Y i = 0 := by
  simpa [PhaseDrift.frequency] using (subtract (fun _ => 1) X Y).symm

def inner (o z i : Fin d) := i ≠ o ∧ i ≠ z

theorem endpoints (a : A o = 0) (b : A z ≠ 0)
    (e : PhaseDrift.frequency A X = PhaseDrift.frequency A Y)
    (m : ∀ i, inner o z i → diff X Y i = 0) : PhaseDrift.counts X = PhaseDrift.counts Y := by
  have h : ∑ i, diff X Y i*A i = 0 := (subtract A X Y).symm.trans (sub_eq_zero.mpr e)
  rw [sum_eq_single_of_mem z (mem_univ _)] at h
  · have l : diff X Y z = 0 := (mul_eq_zero.mp h).resolve_right b
    have r (i) (k : i ≠ o) : diff X Y i = 0 := by
      by_cases t : i = z
      · rwa [t]
      exact m i ⟨k,t⟩
    have v := total X Y
    rw [sum_eq_single_of_mem o (mem_univ _) (fun i _ => r i)] at v
    funext i
    apply Nat.cast_injective (R:=ℝ)
    apply sub_eq_zero.mp
    by_cases g : i = o
    · rw [g];exact v
    exact r i g
  intro i _ t
  by_cases k : i = o
  · rw [k,a,mul_zero]
  rw [m i ⟨k,t⟩,zero_mul]

end ClockNetwork.CompactGrid
