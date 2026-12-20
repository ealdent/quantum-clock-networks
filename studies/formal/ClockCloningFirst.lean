import Formal.ClockCloningWave

/-!
Fourier coefficients after projecting the first output onto the target.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Cloning
open Readout Resonance Register Witness

open scoped ComplexConjugate
variable {d : ℕ} [NeZero d] {a : ℝ}
variable {J : Type} [Fintype J]
open MeasureTheory
open scoped RingHaar

variable (A : Matrix3 d)

theorem entries (s : Shift d) (k : ZMod d) :
    (packet A s).total (k-residue s) = ∑ i, ∑ j, cut A s i j k :=
  sum_congr rfl fun i _ => (isolated A s i k id rfl).symm

theorem one_term (z : Circle) (i j k : ZMod d) :
    ∑ s : Shift d, cut A s i j k * mode (s.val-k.val) z =
      A i j k * mode ((j.val:ℤ)-i.val) z := by
  rw [sum_eq_single_of_mem (label i j k) (mem_univ _),cut,if_pos rfl]
  · congr 2
    change charge i j k - k.val = (j.val:ℤ) - i.val
    unfold charge
    abel
  intro s _ h
  rw [cut,if_neg (Ne.symm h),zero_mul]

theorem collected (z : Circle) (k : ZMod d) :
    polynomial (fun s : Shift d => s.val - k.val)
      (fun s => (packet A s).total (k-residue s)) z =
      ∑ j, ∑ i, A i j k * mode ((j.val:ℤ)-i.val) z := by
  simp only [polynomial,entries,sum_mul]
  rw [sum_comm, sum_comm (f:=fun j i => A i j k * _)]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun j _ => one_term A z i j k

theorem first_poly (z : Circle) (k : ZMod d) :
    firstAmp A z k = amp d ^ 2 *
      polynomial (fun s : Shift d => s.val - k.val)
        (fun s => (packet A s).total (k-residue s)) z := by
  rw [collected]
  simp only [firstAmp,input,map_mul,amp_real,conjugate,neg_neg,applyMap,mul_sum]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  rw [sub_eq_add_neg,← mode_mul]
  ring

theorem first_average (k : ZMod d) :
    (∫ z, Complex.normSq (firstAmp A z k) ∂RingHaar.uniform) =
      (∑ s, Complex.normSq ((packet A s).total (k-residue s))) / (d:ℝ)^2 := by
  have p : Function.Injective (fun s : Shift d => s.val - k.val) :=
    fun _ _ e => Subtype.ext (sub_left_inj.mp e)
  simp only [first_poly,average p,weight]

end ClockNetwork.Cloning
