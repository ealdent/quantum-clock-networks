import Formal.ClockBinarySignTest

/-!
The maximum Born functional on a signed Hermitian
matrix is the sum of its positive eigenvalues counted
with multiplicity. The statement checks all binary
effects on the full matrix space.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.BinarySign
open Readout Resonance Register Offset Apparatus Grouped

open Reservoir BinaryStates Selection
open scoped ComplexConjugate
variable {Z J : Type} [Fintype Z] [Fintype J] [DecidableEq J]
variable {A T U : Operator Z} {D : Mat Z} {a : ℝ} {v : Z → ℂ}

variable (B : Reservoir.Basis A J)

def gain := ∑ j, max (B.energy j) 0

theorem upper (h : Effect T) : probability T (mat A) ≤ gain B := by
  rw [signed_mean B]
  refine sum_le_sum fun j _ => ?_
  rcases le_total (B.energy j) 0 with g|g
  · exact (mul_nonpos_of_nonpos_of_nonneg g (h.lower _)).trans (le_max_right ..)
  apply le_trans _ (le_max_left ..)
  exact mul_le_of_le_one_right g ((h.upper _).trans_eq (norm_one B j))

theorem attains : probability (test B) (mat A) = gain B := by
  rw [signed_mean B]
  apply sum_congr rfl
  intro j _
  rw [mean,acts B (B.eigen j),dot_scale_r,dot_self,norm_one B,
    Complex.ofReal_one,mul_one,Complex.ofReal_re]
  unfold value
  split_ifs with p q
  · rw [mul_one,max_eq_left p.le]
  · rw [mul_zero,max_eq_right q.le]
  rw [show B.energy j = 0 from by linarith,zero_mul,max_self]

def choice (h : D.IsHermitian) := test (energyBasis (symmetric h))
def positive (h : D.IsHermitian) := gain (energyBasis (symmetric h))

theorem optimal (h : D.IsHermitian) :
    Effect (choice h) ∧ probability (choice h) D = positive h ∧
    ∀ T, Effect T → probability T D ≤ positive h := by
  let Q := energyBasis (symmetric h)
  exact ⟨effect Q,by simpa only [matrix] using attains Q,
    fun _ e => by simpa only [matrix] using upper Q e⟩

theorem maximum (h : D.IsHermitian) :
    IsGreatest {x : ℝ | ∃ T, Effect T ∧ probability T D = x} (positive h) := by
  obtain ⟨u,g,v⟩ := optimal h
  refine ⟨⟨choice h,u,g⟩,?_⟩
  rintro _ ⟨T,k,rfl⟩
  exact v _ k

end ClockNetwork.BinarySign
