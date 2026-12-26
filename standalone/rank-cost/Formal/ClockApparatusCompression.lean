import Formal.ClockApparatusReference

/-!
Calibration on all input states identifies the full
sesquilinear form. The real polarization identity already
suffices to show commutation for stationary references.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Apparatus
open Readout Resonance Register

variable {X Y : Type} [Fintype X] [Fintype Y]

open Selection Witness

theorem real_symmetric (M : Operator X) (h : SymmetricOp M) (u v : X → ℂ) :
    (dot v (M u)).re = (dot u (M v)).re := by
  rw [h,← dual,Complex.conj_re]

theorem polarization (M : Operator X) (h : SymmetricOp M) (u v : X → ℂ) :
    mean M (u+v) = mean M u + mean M v + 2*(dot u (M v)).re := by
  have g (t : X → ℂ) : dot (u+v) t = dot u t + dot v t := by
    rw [← dual,dot_add_r,map_add,dual,dual]
  rw [mean,g,map_add,dot_add_r,dot_add_r,Complex.add_re,Complex.add_re,Complex.add_re,
    real_symmetric M h v u,mean,mean]
  ring

theorem equal (u v : X → ℂ) (h : ∀ w, (dot w u).re = (dot w v).re) : u = v := by
  apply sub_eq_zero.mp
  apply (weight_zero (u-v)).mp
  rw [← Complex.ofReal_re (weight _),← dot_self,dot_sub_r,Complex.sub_re,h,sub_self]

variable (r : Reference Y) (T : Operator (X × Y)) (M : Operator X)
theorem compressed (s : SymmetricOp T) (t : SymmetricOp M)
    (h : ∀ u, mean T (product u r.state) = mean M u) (u v : X → ℂ) :
    (dot (product u r.state) (T (product v r.state))).re = (dot u (M v)).re := by
  have e : product (u+v) r.state = product u r.state + product v r.state := by
    funext z; simp only [product,Pi.add_apply,add_mul]
  have f := h (u+v)
  rw [e,polarization T s,polarization M t,h,h] at f
  linarith only [f]

end ClockNetwork.Apparatus
