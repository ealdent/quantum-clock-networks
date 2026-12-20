import Formal.ClockBandClockModes

/-!
Mix the r orthogonal matched Fourier vectors uniformly.
Every populated vector has exactly the same total energy.
The family can be made arbitrarily mixed by increasing r.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.BandClock
open Readout Resonance Register Offset Apparatus Grouped

open OrbitRead CircuitRead Batch BinaryStates BinarySign EnergyShell Selection Witness
open ToneRead (spin signed)
open scoped ComplexConjugate Kronecker
variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J]
variable {r d n : ℕ} {i j : Fin d} {s t : ℝ} {f e : Bool}
variable {x y : Site d} {m l : Fin r}


def amount (d r : ℕ) : ℝ := ((r:ℝ)*d)⁻¹

def band (d r : ℕ) := ∑ k : Fin r, amount d r • ray (atom d k.val)

theorem squared {k : ℕ} (h : k < d) : weight (atom d k) = (d:ℝ) := by
  have g := orthogonal h h
  rw [dot_self,if_pos rfl] at g
  exact_mod_cast g

theorem source (b : 0 < r) (h : r ≤ d) : State (band d r) := by
  have p : 0 < d := b.trans_le h
  refine ⟨sum_psd _ _ (fun _ => by unfold amount;positivity),?_⟩
  have a (k : Fin r) : weight (atom d k.val) = (d:ℝ) := squared (k.isLt.trans_le h)
  simp only [band,Matrix.trace_sum,Matrix.trace_smul,trace_ray,a,Complex.real_smul,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,amount]
  push_cast
  have u : (r:ℂ) ≠ 0 := by exact_mod_cast b.ne'
  have v : (d:ℂ) ≠ 0 := by exact_mod_cast p.ne'
  field_simp

theorem present (u : band d r x y ≠ 0) : x.1 = x.2 ∧ y.1 = y.2 := by
  constructor <;> by_contra p <;> apply u <;>
    simp [band,Matrix.sum_apply,ray,Matrix.vecMulVec_apply,atom,p]

def localClock (d : ℕ) : Site d → ℝ := ExchangeRead.localFreq (FlatClock.first d)
def total (d : ℕ) := EnergyShell.energy (FlatClock.first d) (FlatClock.second d)

theorem energy (a : x.1 = x.2) : total d x = (d:ℝ)-1 := by
  rw [total,EnergyShell.energy,a]
  exact (FlatClock.spectra d x.2).2.2

theorem confined (d r : ℕ) :
    Confined (FlatClock.first d) (FlatClock.second d) ((d:ℝ)-1) (band d r) :=
  fun _ _ g => ⟨energy (present g).1,energy (present g).2⟩

theorem stationary (d r : ℕ) : ExchangeRead.Stationary (total d) (band d r) :=
  fun _ _ a => (energy (present a).1).trans (energy (present a).2).symm

theorem commute {A B : Z → ℝ} {ρ : Mat (Z × Z)} {E : ℝ} (h : Confined A B E ρ) :
    Commute (totalLaw A B) ρ := by
  show _ * _ = _ * _
  ext i j : 1
  rw [totalLaw,Matrix.diagonal_mul,Matrix.mul_diagonal]
  by_cases g : ρ i j = 0
  · rw [g,zero_mul,mul_zero]
  have p := h _ _ g
  rw [p.1,p.2,mul_comm]

theorem conserved (d r : ℕ) :
    Commute (totalLaw (FlatClock.first d) (FlatClock.second d)) (band d r) :=
  commute (confined d r)

end ClockNetwork.BandClock
