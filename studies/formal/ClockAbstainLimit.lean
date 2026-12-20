import Formal.ClockAbstainScalar

/-!
Combine the two decisions with the inconclusive
effect. For equal priors the maximum conclusive mass
of a saturated block is its weight multiplied by one
minus the absolute cosine of the delay angle.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Abstain
open Readout Resonance Register Offset Apparatus Grouped

open Real
open scoped ComplexConjugate
variable {a r d e b : ℝ} {z w u : ℂ}

def cap (a r : ℝ) (u : ℂ) := if r=a then a*(1-|u.re|) else 0
def scale (u : ℂ) := 1 / (2*(1+|u.re|))

theorem shared (p : 0 ≤ d) (v : 0 ≤ e)
    (h : ‖-(d:ℂ) * u + -(e:ℂ) * conj u‖ ≤ 1-(d+e)) :
    (d+e)*(1+|u.re|) ≤ 1 := by
  have b := (Complex.abs_re_le_norm _).trans h
  rw [Complex.add_re,Complex.mul_re,Complex.mul_re,Complex.neg_re,Complex.ofReal_re,
    Complex.neg_re,Complex.ofReal_re,Complex.neg_im,Complex.ofReal_im,Complex.neg_im,
    Complex.ofReal_im,Complex.conj_re,Complex.conj_im] at b
  ring_nf at b
  have y : |-(d+e)*u.re| ≤ 1-(d+e) := by
    ring_nf
    rwa [mul_comm e u.re]
  rw [abs_mul,abs_neg,abs_of_nonneg (add_nonneg p v)] at y
  linarith

theorem limit (p : 0 ≤ r) (g : r ≤ a) (h : ‖z‖ ≤ d) (k : ‖w‖ ≤ e)
    (v : ‖z+w‖ ≤ 1-(d+e)) (q : ‖u‖ = 1)
    (m : reading a r d z (conj u) = 0) (n : reading a r e w u = 0) :
    (reading a r d z u + reading a r e w (conj u))/2 ≤ cap a r u := by
  have c : ‖conj u‖ = 1 := by simpa only [Complex.norm_conj] using q
  rcases g.eq_or_lt with l|l
  · subst r
    rcases p.eq_or_lt with rfl|l
    · simp [reading,cap]
    have x := align l h c m
    rw [starRingEnd_self_apply] at x
    have y := align l k q n
    rw [x,y] at v ⊢
    have j := shared ((norm_nonneg _).trans h) ((norm_nonneg _).trans k) v
    rw [right _ _ q,right _ _ c,Complex.conj_re,cap,if_pos rfl]
    have b : 0 ≤ 1-|u.re| := sub_nonneg.mpr ((Complex.abs_re_le_norm u).trans_eq q)
    have o := mul_le_mul_of_nonneg_right j (mul_nonneg l.le b)
    have e' : 1-u.re^2 = (1-|u.re|)*(1+|u.re|) := by
      rw [mul_comm (1-|u.re|),← sq_sub_sq,one_pow,sq_abs]
    rw [e'];linarith only [o]
  obtain ⟨rfl,rfl⟩ := full_rank p l h c m
  obtain ⟨rfl,rfl⟩ := full_rank p l k q n
  simp [cap,l.ne,reading]

theorem achieves (a : ℝ) (q : ‖u‖ = 1) :
    reading a a (scale u) (-(scale u:ℂ)*u) u = cap a a u := by
  rw [right _ _ q,cap,if_pos rfl,scale]
  have e : 1-u.re^2 = (1-|u.re|)*(1+|u.re|) := by
    rw [mul_comm (1-|u.re|),← sq_sub_sq,one_pow,sq_abs]
  rw [e]
  field_simp

end ClockNetwork.Abstain
