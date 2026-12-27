import Formal.ClockOddBendFactor

/-!
A one-variable Taylor bound gives a continuous scaled coefficient on the two-variable space of total spans and split fractions. The quotient is well-defined even for an identically zero subinterval.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.OddBend
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open scoped ComplexConjugate Matrix
open Filter Topology
open UnitaryClock (Model)
open OddLag (First center)
variable {X : Type} [Fintype X] {U : Mat X} {C : Model U} {x : X → ℂ}
variable {p q f g : X → ℝ} {n k j m : ℕ} {s t a b c u v : ℝ}
variable {A B : ℝ × ℝ → ℂ} {R L : ℝ → ℝ} {z : ℂ}

def rem (p f : X → ℝ) (n : ℕ) (t : ℝ) :=
  (OddLag.wave p f t - OddPower.polynomial p f n t) / (t:ℂ)^n

theorem rem_zero (p f : X → ℝ) (b : 0 < n) : rem p f n 0 = 0 := by
  simp [rem,zero_pow b.ne']

theorem regular (p f : X → ℝ) (b : 0 < n) : ContinuousAt (rem p f n) 0 := by
  rw [ContinuousAt,rem_zero p f b]
  exact OddPower.error p f n

theorem split_power (p f : X → ℝ) (n : ℕ) (z : ℂ) (t : ℝ) :
    (z * OddLag.wave p f t).im = (z * OddPower.polynomial p f n t).im +
      (z * rem p f n t).im * t^n := by
  have a : OddLag.wave p f t =
      OddPower.polynomial p f n t + rem p f n t * ((t^n : ℝ):ℂ) := by
    by_cases h : t = 0
    · subst t
      simp [OddLag.wave,OddPower.polynomial,OddPower.approx,ToneRead.spin,rotation,
        Finset.sum_range_succ',zero_pow,rem]
    rw [rem,Complex.ofReal_pow,div_mul_cancel₀ _ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr h))]
    ring
  rw [a,mul_add,← mul_assoc,Complex.add_im,Complex.mul_im (z * rem p f n t),Complex.ofReal_im,Complex.ofReal_re]
  ring

theorem formula (b : 0 < n) (h : ∀ t, (z * OddPower.polynomial p f n t).im = c * t^n)
    (w : Continuous L) :
    Factored n (fun s => z * OddLag.wave p f (L s.2*s.1)) (fun u => c * L u^n) := by
  let d := fun s : ℝ × ℝ => L s.2*s.1
  have m : Continuous d := (w.comp continuous_snd).mul continuous_fst
  refine ⟨continuous_const.mul ((OddLag.continuous p f).comp m),
    fun s => (c + (z * rem p f n (d s)).im) * L s.2^n,?_,?_,?_⟩
  · intro u
    have j : ContinuousAt (rem p f n) (d (0,u)) := by
      simpa [d] using regular p f b
    have y : ContinuousAt (fun s => rem p f n (d s)) (0,u) :=
      j.comp m.continuousAt
    exact (continuousAt_const.add (Complex.continuous_im.continuousAt.comp
      (continuousAt_const.mul y))).mul ((w.comp continuous_snd).continuousAt.pow _)
  · intro u
    simp [d,rem_zero p f b]
  intro s
  simp only [split_power p f n z,h,d,mul_pow,add_mul,mul_assoc]

end ClockNetwork.OddBend
