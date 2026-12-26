import Formal.ClockSpectrumCubics

/-!
The same division handles monic quartics and quintics. Ordering
proves each discarded linear factor is nonzero at later roots.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Spectrum
open Readout Resonance Register Offset Apparatus

theorem degree_four (a b c d x y z u : ℝ)
    (h0 : x < y) (h1 : y < z) (h2 : z < u)
    (r0 : q4 a b c d x=0)
    (r1 : q4 a b c d y=0)
    (r2 : q4 a b c d z=0)
    (r3 : q4 a b c d u=0) :
    (∀ t, q4 a b c d t=0 ↔ t=x ∨ t=y ∨ t=z ∨ t=u) ∧
    x+y+z+u = -a ∧ x^2+y^2+z^2+u^2 = a^2-2*b := by
  have k (t : ℝ) : q4 a b c d t = (t-x)*q3 (a+x) (b+(a+x)*x) (c+(b+(a+x)*x)*x) t := by
    unfold q4 at *
    unfold q3
    linear_combination r0
  have j (t : ℝ) (m : x < t) (u' : q4 a b c d t=0) :
      q3 (a+x) (b+(a+x)*x) (c+(b+(a+x)*x)*x) t=0 := by
    rw [k] at u'
    exact (mul_eq_zero.mp u').resolve_left (sub_ne_zero.mpr (ne_of_gt m))
  obtain ⟨m,o,q⟩ := degree_three _ _ _ y z u h1 h2
    (j y h0 r1) (j z (by linarith) r2) (j u (by linarith) r3)
  refine ⟨?_,by linear_combination o,by linear_combination q⟩
  intro t
  rw [k,mul_eq_zero,sub_eq_zero,m]

theorem degree_five (a b c d e x y z u v : ℝ)
    (h0 : x < y) (h1 : y < z) (h2 : z < u) (h3 : u < v)
    (r0 : q5 a b c d e x=0)
    (r1 : q5 a b c d e y=0)
    (r2 : q5 a b c d e z=0)
    (r3 : q5 a b c d e u=0)
    (r4 : q5 a b c d e v=0) :
    (∀ t, q5 a b c d e t=0 ↔ t=x ∨ t=y ∨ t=z ∨ t=u ∨ t=v) ∧
    x+y+z+u+v = -a ∧ x^2+y^2+z^2+u^2+v^2 = a^2-2*b := by
  have k (t : ℝ) : q5 a b c d e t = (t-x)*q4 (a+x) (b+(a+x)*x) (c+(b+(a+x)*x)*x) (d+(c+(b+(a+x)*x)*x)*x) t := by
    unfold q5 at *
    unfold q4
    linear_combination r0
  have j (t : ℝ) (m : x < t) (u' : q5 a b c d e t=0) :
      q4 (a+x) (b+(a+x)*x) (c+(b+(a+x)*x)*x) (d+(c+(b+(a+x)*x)*x)*x) t=0 := by
    rw [k] at u'
    exact (mul_eq_zero.mp u').resolve_left (sub_ne_zero.mpr (ne_of_gt m))
  obtain ⟨m,o,q⟩ := degree_four _ _ _ _ y z u v h1 h2 h3
    (j y h0 r1) (j z (by linarith) r2) (j u (by linarith) r3) (j v (by linarith) r4)
  refine ⟨?_,by linear_combination o,by linear_combination q⟩
  intro t
  rw [k,mul_eq_zero,sub_eq_zero,m]

end ClockNetwork.Spectrum
