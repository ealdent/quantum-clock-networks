import Formal.ClockCloningEntries

/-!
The least number of Kraus operators in the successful map is one for odd dimension and two for even dimension. This count excludes the failure branch.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Cloning
open Readout Resonance Register Witness

open scoped ComplexConjugate
variable {d : ℕ} [NeZero d] {a : ℝ}
variable {J : Type} [Fintype J]

namespace Unique

theorem odd_iff : Odd d ↔ center d = upper d := by
  rw [← (ZMod.val_injective d).eq_iff,center_val,upper_val,middle]
  have u := NeZero.pos d
  constructor
  · rintro ⟨m,e⟩
    omega
  intro g
  exact ⟨d/2,by omega⟩

def oneK (d : ℕ) [NeZero d] (a : ℝ) : Unit → Matrix3 d := fun _ i j k =>
  if label i j k = shiftAt d false then
    ↑(Real.sqrt (2 / Cloning.peak d a) * perEntry a (i-j) : ℝ) else 0

variable {F : J → Matrix3 d}

theorem collapse_odd (h : 0 ≤ a) (g : Optimal F a) (p : Odd d) :
    output F = output (oneK d a) := by
  have t : shiftAt d false = shiftAt d true :=
    not_ne_iff.mp (fun z => distinct_iff.mp z (odd_iff.mp p))
  rw [same_choi]
  funext i j k m u v
  rw [factorization h (on_line h g),table h g,multiplicity,← t]
  have o := Real.sq_sqrt (div_pos (by norm_num : (0:ℝ) < 2) (peak_pos (d:=d) h)).le
  simp only [choi,Fintype.sum_unique,oneK]
  split_ifs
  all_goals try solve | simp | grind
  all_goals
    rw [Complex.conj_ofReal,← Complex.ofReal_mul,← Complex.ofReal_mul]
    congr 1
    linear_combination -perEntry a (i-j) * perEntry a (m-u) * o

theorem single_iff (h : 0 ≤ a) (g : Optimal F a) :
    (∃ A : Unit → Matrix3 d, output F = output A) ↔ Odd d := by
  constructor
  · rintro ⟨A,v⟩
    exact odd_iff.mpr (one_only h g A v)
  exact fun p => ⟨_,collapse_odd h g p⟩

theorem nonzero (h : 0 ≤ a) (g : Optimal F a) : output F ≠ 0 := by
  intro z
  apply occupied h g false
  rw [← matrix_unit,z]
  rfl

theorem complexity (h : 0 ≤ a) (g : Optimal F a) :
    output F ≠ 0 ∧ (∃ A : Bool → Matrix3 d, output F = output A) ∧
      ((∃ A : Unit → Matrix3 d, output F = output A) ↔ Odd d) :=
  ⟨nonzero h g,⟨_,unique_map h g⟩,single_iff h g⟩

end Unique

end ClockNetwork.Cloning
