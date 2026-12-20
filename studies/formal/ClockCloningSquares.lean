import Formal.ClockCloningRows

/-!
Two square completions, including the equality conditions. Missing
entries of a shorter row are interpreted as zero.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Cloning
open Readout Resonance Register Witness

open scoped ComplexConjugate
variable {d : ℕ} [NeZero d] {a : ℝ}

theorem quotient (x : ℂ) {r : ℝ} (p : 0 < r) :
    r * Complex.normSq (x / (r:ℂ)) = Complex.normSq x / r := by
  rw [Complex.normSq_div,Complex.normSq_ofReal]
  field_simp

theorem pairing (x y : ℂ) (r : ℝ) :
    (x * conj (y / (r:ℂ))).re = (x * conj y).re / r := by
  rw [map_div₀,Complex.conj_ofReal,← mul_div_assoc,Complex.div_ofReal_re]

theorem square (x c : ℂ) {p : ℝ} (h : 0 < p) :
    p * Complex.normSq (x - c / (p:ℂ)) =
      p * Complex.normSq x + p⁻¹ * Complex.normSq c - 2 * (x * conj c).re := by
  rw [Complex.normSq_sub,pairing,mul_sub,mul_add,quotient c h]
  field_simp

namespace Piece
variable (A : Piece d) (q : ZMod d)
def avg := A.total q / ((Witness.count q:ℝ):ℂ)
def residue := ∑ i ∈ A.group q, Complex.normSq (A.z q i - A.avg q)
def shortfall := ((Witness.count q:ℝ) - (A.group q).card) * Complex.normSq (A.avg q)
def waste := A.residue q + A.shortfall q

theorem squares : A.waste q = weight (A.z q) - Complex.normSq (A.total q) / Witness.count q := by
  have p : 0 < (Witness.count q:ℝ) := Nat.cast_pos.mpr (count_pos _)
  have t := quotient (A.total q) p
  change (Witness.count q:ℝ) * Complex.normSq (A.avg q) = _ at t
  have u : (A.total q * conj (A.avg q)).re = Complex.normSq (A.total q) / Witness.count q := by
    rw [avg,pairing,Complex.mul_conj,Complex.ofReal_re]
  unfold waste residue shortfall
  simp only [Complex.normSq_sub,sum_sub_distrib,sum_add_distrib,A.row_mass,
    sum_const,nsmul_eq_mul,← mul_sum,← Complex.re_sum,← sum_mul,A.row_sum,u]
  linarith

theorem residue_nn : 0 ≤ A.residue q := sum_nonneg fun _ _ => Complex.normSq_nonneg _
theorem shortfall_nn : 0 ≤ A.shortfall q :=
  mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (A.rows q))) (Complex.normSq_nonneg _)
theorem waste_nn : 0 ≤ A.waste q := add_nonneg (A.residue_nn q) (A.shortfall_nn q)

theorem tight (h : A.waste q = 0) :
    (∀ i ∈ A.group q, A.z q i = A.avg q) ∧
    ((A.group q).card = Witness.count q ∨ A.avg q = 0) := by
  obtain ⟨s,t⟩ := (add_eq_zero_iff_of_nonneg (A.residue_nn q) (A.shortfall_nn q)).mp h
  refine ⟨fun i k => sub_eq_zero.mp (Complex.normSq_eq_zero.mp
    ((sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _)).mp s i k)),?_⟩
  rcases mul_eq_zero.mp t with l|l
  · exact Or.inl (Nat.cast_injective (R:=ℝ) (sub_eq_zero.mp l).symm)
  exact Or.inr (Complex.normSq_eq_zero.mp l)
end Piece

end ClockNetwork.Cloning
