import Formal.ClockCloningEnsemble

/-!
Fill every larger group and split a tie across the two filters.
Their common amplitude factor uses the central-input load bound.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Cloning
open Readout Resonance Register Witness

open scoped ComplexConjugate
variable {d : ℕ} [NeZero d] {a : ℝ}
variable {J : Type} [Fintype J]

def chooseRow (b : Bool) (q : ZMod d) := if b then other q else majority q

theorem one_side (b : Bool) (q : ZMod d) :
    chooseRow b q = stays q ∨ chooseRow b q = wraps q := by
  cases b <;> simp only [chooseRow,Bool.false_eq_true,if_false,if_true,other,majority] <;>
    split <;> tauto

theorem length (b : Bool) (q : ZMod d) : (chooseRow b q).card = Witness.count q := by
  cases b
  · exact majority_card q
  exact second_card q

def amplitudeAt (a : ℝ) (q : ZMod d) := perEntry a q / Real.sqrt (peak d a)

def filters (d : ℕ) [NeZero d] (a : ℝ) (b : Bool) : Piece d where
  group := chooseRow b
  side := one_side b
  z q i := if i ∈ chooseRow b q then (amplitudeAt a q:ℂ) else 0
  off _ _ h := if_neg h

theorem emitted (h : 0 ≤ a) (b : Bool) (q i : ZMod d) :
    Complex.normSq ((filters d a b).z q i) =
      hit (chooseRow b q) i * (perEntry a q)^2 / peak d a := by
  simp only [filters,hit,amplitudeAt]
  split
  · rw [Complex.normSq_ofReal,← sq,div_pow,Real.sq_sqrt (peak_pos h).le,one_mul]
  simp

theorem valid (h : 0 ≤ a) : Ensemble.fits (filters d a) := by
  intro i
  rw [Fintype.sum_bool,Piece.load,Piece.load,add_comm,← sum_add_distrib]
  simp only [emitted h,← add_div,← add_mul,← sum_div]
  rw [div_le_iff₀ (peak_pos h),one_mul]
  exact sum_le_sum fun q _ => mul_le_mul_of_nonneg_right (two q i) (sq_nonneg _)

theorem mass_formula (h : 0 ≤ a) (b : Bool) :
    (filters d a b).mass = volume d a / peak d a := by
  rw [Piece.mass,volume,sum_div]
  apply sum_congr rfl
  intro q _
  rw [← Piece.row_mass]
  have t (i : ZMod d) (g : i ∈ (filters d a b).group q) :
      Complex.normSq ((filters d a b).z q i) = (perEntry a q)^2 / peak d a := by
    rw [emitted h,hit,if_pos (show i ∈ chooseRow b q from g),one_mul]
  rw [sum_congr rfl t,sum_const,nsmul_eq_mul,
    show ((filters d a b).group q).card = Witness.count q from length b q,mul_div_assoc]

theorem size_formula (h : 0 ≤ a) :
    Ensemble.amount (filters d a) = 2 * volume d a / peak d a := by
  rw [Ensemble.amount,Fintype.sum_bool,mass_formula h,mass_formula h,two_mul,add_div]

end ClockNetwork.Cloning
