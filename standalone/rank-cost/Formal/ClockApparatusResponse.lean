import Formal.ClockApparatusDeviation

/-!
Evaluate conservation on product inputs and use
polarization to extract the observer's effective law.
Only deviations of the reference from its own mean enter.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Apparatus
open Readout Resonance Register

variable {X Y : Type} [Fintype X] [Fintype Y]

open Witness Selection
variable (r : Reference Y) (H : Operator X)
def drift := miss r.law r.center r.state
omit [Fintype X] in
theorem together (u : X → ℂ) :
    joined H r.law (product u r.state) =
      product (H u) r.state + product u (drift r) + (r.center:ℂ) • product u r.state := by
  have f := action u r.state H r.law 0 r.center
  rw [zero_add,Witness.miss,Witness.miss,Complex.ofReal_zero,zero_smul,sub_zero] at f
  exact sub_eq_iff_eq_add.mp f

theorem offset_inner (T : Operator (X × Y)) (M : Operator X)
    (s : SymmetricOp T) (t : SymmetricOp M)
    (h : ∀ u, mean T (product u r.state) = mean M u) (u v : X → ℂ) :
    (dot (joined H r.law (product u r.state)) (T (product v r.state))).re =
      (dot (H u) (M v)).re + (dot (product u (drift r)) (T (product v r.state))).re +
        r.center * (dot u (M v)).re := by
  have l (x y z : X × Y → ℂ) : dot (x+y) z = dot x z + dot y z := by
    rw [← dual,dot_add_r,map_add,dual,dual]
  rw [together,l,l,dot_scale_l,Complex.conj_ofReal,Complex.add_re,Complex.add_re,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    compressed r _ _ s t h,compressed r _ _ s t h]

variable (M : Operator X) (s : SymmetricOp H) (t : SymmetricOp M) (f : r.realizes H M)
include s t f

theorem spread (u v : X → ℂ) :
    bracket H M u v ^ 2 ≤ r.variance * weight u * weight v := by
  obtain ⟨T,g,c,h⟩ := f
  have w := conserved _ _ (joined_sym _ _ s r.herm) g.herm c (product u r.state) (product v r.state)
  have l (i j : X × Y → ℂ) : (dot i j).re = (dot j i).re := by rw [← dual,Complex.conj_re]
  rw [bracket,l (T _),offset_inner r H T M g.herm t h,offset_inner r H T M g.herm t h,
    real_symmetric M t v u] at w
  have q : bracket H M u v =
      (dot (product v (drift r)) (T (product u r.state))).re -
      (dot (product u (drift r)) (T (product v r.state))).re := by
    rw [bracket,← dual (H v) (M u),Complex.conj_re]
    linarith only [w]
  have j := sq_nonneg ((dot (product v (drift r)) (T (product u r.state))).re +
      (dot (product u (drift r)) (T (product v r.state))).re)
  rw [q,drift]
  unfold drift at j
  linarith only [half_bound r T g u v,half_bound r T g v u,j]

end ClockNetwork.Apparatus
