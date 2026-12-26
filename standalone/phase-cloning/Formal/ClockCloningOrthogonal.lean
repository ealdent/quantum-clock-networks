import Formal.ClockCloningPowers

/-!
Two saturated input columns must be orthogonal. Test coherent superpositions of the two to capture both parts of their inner product.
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

def probe (i l : ZMod d) (z : ℂ) : Row d :=
  fun x => (if x = i then z else 0) + if x = l then 1 else 0

theorem probe_weight {i l : ZMod d} (v : i ≠ l) (z : ℂ) :
    weight (probe i l z) = Complex.normSq z + 1 := by
  rw [weight,two_term v]
  · simp [probe,v,Ne.symm v]
  intro x t u
  simp [probe,t,u]

theorem action (A : Matrix3 d) (i l j k : ZMod d) (z : ℂ) :
    applyMap A (probe i l z) j k = z * A i j k + A l j k := by
  simp [probe,applyMap,mul_add,sum_add_distrib,mul_comm]

def innerColumn (A : Matrix3 d) (i l : ZMod d) :=
  ∑ k, ∑ j, A i j k * conj (A l j k)

theorem norm_expansion (A : Matrix3 d) (i l : ZMod d) (z : ℂ) :
    normOut A (probe i l z) =
      Complex.normSq z * column A i + column A l + 2 * (z * innerColumn A i l).re := by
  simp only [normOut,action,Complex.normSq_add,map_mul,column,innerColumn,mul_sum,
    Complex.re_sum,← sum_add_distrib,mul_assoc]

variable {F : J → Matrix3 d}

theorem nonpositive {i l : ZMod d} (t : Contractive F) (v : i ≠ l)
    (x : load F i = 1) (y : load F l = 1) (z : ℂ) :
    (z * ∑ r, innerColumn (F r) i l).re ≤ 0 := by
  have h := t (probe i l z)
  simp only [norm_expansion,probe_weight v,sum_add_distrib,← mul_sum,← Complex.re_sum] at h
  unfold load at x y
  rw [x,y,mul_one] at h
  linarith

theorem orthogonal {i l : ZMod d} (t : Contractive F) (v : i ≠ l)
    (x : load F i = 1) (y : load F l = 1) :
    ∑ r, innerColumn (F r) i l = 0 := by
  have e := nonpositive t v x y (conj (∑ r, innerColumn (F r) i l))
  rw [← Complex.normSq_eq_conj_mul_self,Complex.ofReal_re] at e
  exact Complex.normSq_eq_zero.mp (le_antisymm e (Complex.normSq_nonneg _))

end Unique

end ClockNetwork.Cloning
