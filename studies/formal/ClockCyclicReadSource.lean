import Formal.ClockCyclicReadReturn

/-!
A stationary Fourier mixture with arbitrary probability weights across the r orthogonal modes. The input purity is exactly the collision probability of that distribution.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.CyclicRead
open Readout Resonance Register Offset Apparatus Grouped

open Real EnergyShell BinaryStates BinaryPurity Selection Witness
open QuadraticLadder (diagonalMass)
open ToneRead (spin)
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {Z I : Type} [Fintype Z] [Fintype I]
variable {ρ σ : Mat Z} {F H : Z → ℝ} {m n d r : ℕ} {s t : ℝ} {i j : Z}
open BinarySign (mat op)
open ExchangeRead (shifted angle)
variable {A B : Mat Z} {T : Operator Z} {k l : Fin m}
open BandClock (Site band node atom localClock)
variable {P δ : ℝ} {x y : Site d} {w : Fin r → ℝ}


def Law (w : Fin r → ℝ) := (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1
def source (d : ℕ) (w : Fin r → ℝ) := ∑ i, (w i / (d:ℝ)) • ray (atom d i.val)
def squareMass (w : Fin r → ℝ) := ∑ i, w i ^ 2

theorem state (p : 0 < d) (q : r ≤ d) (h : Law w) : State (source d w) := by
  refine ⟨sum_psd _ _ (fun i => div_nonneg (h.1 i) (Nat.cast_nonneg _)),?_⟩
  have e (i : Fin r) : weight (atom d i.val) = (d:ℝ) :=
    BandClock.squared (i.isLt.trans_le q)
  have k (i : Fin r) : Complex.ofReal (w i / (d:ℝ)) * (↑(d:ℝ):ℂ) = (w i:ℂ) := by
    rw [← Complex.ofReal_mul,div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr p.ne')]
  simp only [source,Matrix.trace_sum,Matrix.trace_smul,trace_ray,e,
    Complex.real_smul,k,← Complex.ofReal_sum,h.2,Complex.ofReal_one]

theorem purity_source (p : 0 < d) (q : r ≤ d) (w : Fin r → ℝ) :
    purity (source d w) = squareMass w := by
  have v (i j : Fin r) : Complex.normSq (dot (atom d i.val) (atom d j.val)) =
      if i = j then (d:ℝ)^2 else 0 := by
    simp only [BandClock.orthogonal (i.isLt.trans_le q) (j.isLt.trans_le q),← Fin.ext_iff]
    split <;> simp [sq]
  simp only [source,purity,Matrix.sum_mul,Matrix.mul_sum,Matrix.smul_mul,
    Matrix.mul_smul,Matrix.trace_sum,Matrix.trace_smul,trace_product,
    Complex.re_sum,Complex.real_smul,Complex.re_ofReal_mul,Complex.ofReal_re,
    v,mul_ite,mul_zero,sum_ite_eq',mem_univ,if_true,squareMass]
  exact sum_congr rfl fun i _ => by field_simp

theorem matched (g : source d w x y ≠ 0) : x.1 = x.2 ∧ y.1 = y.2 := by
  constructor <;> by_contra e <;> apply g <;>
    simp [source,Matrix.sum_apply,Matrix.smul_apply,ray,Matrix.vecMulVec_apply,atom,e]

theorem stationary (d : ℕ) (w : Fin r → ℝ) :
    ExchangeRead.Stationary (BandClock.total d) (source d w) :=
  fun _ _ a => (BandClock.energy (matched a).1).trans (BandClock.energy (matched a).2).symm

end ClockNetwork.CyclicRead
