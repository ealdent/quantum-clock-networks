import Formal.ClockPhaseCodeAlign

/-!
For a finite family of lines, two products rotate at
the same rate exactly when the corresponding weighted
frequency sums agree. Repeated entries are allowed.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.SpectralDirection
open Readout Resonance Register Offset Apparatus Grouped

open Density Storage
open scoped ComplexConjugate
variable {I J : Type} [Fintype I] {ω : I → ℝ} {z c : I → ℂ} {ε : ℝ}

def rate (ω : I → ℝ) (m : I → ℕ) := ∑ i, (m i:ℝ)*ω i
def word (z : I → ℂ) (m : I → ℕ) := ∏ i, z i ^ m i

def Compatible (ω : I → ℝ) (z : I → ℂ) :=
  ∀ m n, rate ω m = rate ω n → word z m = word z n

def moment (c : I → ℂ) (m n : I → ℕ) := word c m * conj (word c n)

def Witness (ω : I → ℝ) (c : I → ℂ) :=
  ∃ m n, rate ω m = rate ω n ∧ (moment c m n).im ≠ 0

theorem rotating (ω : I → ℝ) (m : I → ℕ) (t : ℝ) :
    word (fun i => rotation (ω i) t) m = rotation (rate ω m) t := by
  simp only [word,rate,Density.power,Density.sum]

theorem magnitude (h : ∀ i, ‖z i‖ = 1) (m : I → ℕ) : ‖word z m‖ = 1 := by
  simp [word,norm_prod,h]

variable (z) in
theorem centered (m : ℕ) :
    ∑ k : Box I m, Density.coefficient m z k * word z (fun i => (k i).val) =
      (∏ i, z i)^m := by
  have g (i : I) : z i ^m = ∑ j : Fin (m+1), Density.factor m (z i) j * (z i)^j.val := by
    rw [← Density.single]
    congr 1
    unfold Density.mid
    ring
  rw [← prod_pow]
  simp_rw [g]
  rw [Fintype.prod_sum]
  exact sum_congr rfl fun k _ => by rw [prod_mul_distrib]; rfl

end ClockNetwork.SpectralDirection
