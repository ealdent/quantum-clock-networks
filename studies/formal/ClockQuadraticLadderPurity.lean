import Formal.ClockQuadraticLadderValue

/-!
A general exchange bound in terms of purity and the squared populations. For a normalized Fourier band both quantities are explicit.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.QuadraticLadder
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

open GridRadius (Best Hidden Fits Ends Feasible)
open CompactGrid (Supports Least)
open TwoRead (Weak)
variable {v : Fin d → ℤ} {R D : ℕ}

open Real
open GridRadius (code)
open FiniteLadder (OnGrid)
variable {τ ε : ℝ}


open scoped ComplexOrder MatrixOrder

def diagonalMass (ρ : Mat Z) := ∑ i, ‖ρ i i‖^2

theorem mass (h : State ρ) :
    BinaryPurity.purity ρ = ∑ i, ∑ j, ‖ρ i j‖^2 := by
  simp only [BinaryPurity.purity,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Complex.re_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have u : ρ j i = conj (ρ i j) := (h.positive.isHermitian.apply j i).symm
  rw [u,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

theorem purity_bound (h : State ρ) (F : Z → ℝ) (s : ℝ) :
    ExchangeRead.contrast F ρ s + diagonalMass ρ ≤ BinaryPurity.purity ρ := by
  rw [ExchangeRead.contrast,Fintype.sum_prod_type,diagonalMass,← sum_add_distrib,mass h]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_ite_eq (s:=univ) i (fun j => ‖ρ i j‖^2) |>.trans (if_pos (mem_univ i)),← sum_add_distrib]
  apply sum_le_sum
  intro j _
  by_cases e : i = j
  · subst j
    simp [ExchangeRead.signal,ExchangeRead.angle]
  rw [if_neg e,add_zero]
  exact mul_le_of_le_one_left (sq_nonneg _) (Real.abs_sin_le_one _)

theorem pure (p : 0 < r) (q : r ≤ d) :
    BinaryPurity.purity (band d r) = 1/(r:ℝ) := by
  have e (i j : Fin r) : Complex.normSq (dot (atom d i.val) (atom d j.val)) =
      if i = j then (d:ℝ)^2 else 0 := by
    simp only [BandClock.orthogonal (i.isLt.trans_le q) (j.isLt.trans_le q),← Fin.ext_iff]
    split <;> simp [sq]
  simp only [BinaryPurity.purity,band,Matrix.sum_mul,Matrix.smul_mul,
    Matrix.mul_smul,Matrix.trace_sum,Matrix.trace_smul,BinaryPurity.trace_product,
    Complex.re_sum,Complex.real_smul,Complex.re_ofReal_mul,Complex.ofReal_re,mul_sum,e,
    mul_ite,mul_zero,sum_ite_eq',mem_univ,if_true,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,BandClock.amount]
  have h : 0 < d := p.trans_le q
  field_simp

theorem populations (p : 0 < r) (q : r ≤ d) :
    diagonalMass (band d r) = 1/(d:ℝ) := by
  have t (i : Fin d) : ∑ j, ‖band d r (i,j) (i,j)‖^2 = (1/(d:ℝ))^2 := by
    rw [sum_eq_single_of_mem i (mem_univ _),population p]
    · simp [one_div]
    intro j _ b
    have n : band d r (i,j) (i,j) = 0 :=
      Classical.byContradiction fun a => b (BandClock.present a).1.symm
    simp [n]
  rw [diagonalMass,Fintype.sum_prod_type]
  have h : 0 < d := p.trans_le q
  simp only [t,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
  field_simp

theorem contrast (p : 0 < r) (q : r ≤ d) (F : Site d → ℝ) (s : ℝ) :
    ExchangeRead.contrast F (band d r) s ≤ 1/r-1/(d:ℝ) := by
  have v := purity_bound (BandClock.source p q) F s
  rw [pure p q,populations p q] at v
  exact le_sub_iff_add_le.mpr v

end ClockNetwork.QuadraticLadder
