import Formal.ClockLampDeficitLocal

/-!
Averaging the quadratic part uses just three matrix entries.
The loss identity holds for any weighted vectors with the same
two squared lengths and overlap.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampDeficit
open Readout Resonance Register Offset Apparatus Grouped

open LampLimit LampOrbit FiniteDial Spectrum
open scoped ComplexConjugate
variable {w m : ℝ} {l : ℂ}
variable {A : Type} [Fintype A] (q : A → ℝ) (u v : A → ℂ)

theorem mixed (l : ℂ) :
    ∑ i, q i * (conj l * (u i*conj (v i))).re = (conj l * LampLimit.inner q u v).re := by
  simp only [LampLimit.inner,mul_sum,Complex.re_sum,mul_left_comm (conj l) ((q _:ℝ):ℂ),
    Complex.re_ofReal_mul]

theorem mean_major (f : energy q u = w) (g : energy q v = w)
    (d : LampLimit.inner q u v = l) (m2 : m^2 = w^2 - Complex.normSq l) :
    ∑ i, q i * major w l (u i) (v i) = 2*m^2 := by
  have e : ∑ i, q i * (conj l * (u i*conj (v i))).re = Complex.normSq l := by
    rw [mixed,d,mul_comm,Complex.mul_conj,Complex.ofReal_re]
  unfold LampLimit.energy at f g
  simp only [major,mul_sub,mul_left_comm (q _) w,mul_left_comm (q _) (2:ℝ),
    mul_add,sum_sub_distrib,sum_add_distrib,← mul_sum,f,g,e,m2]
  ring

theorem average (b : 0 < m) (h : 0 ≤ w) (f : energy q u = w) (g : energy q v = w)
    (d : LampLimit.inner q u v = l) (m2 : m^2 = w^2 - Complex.normSq l) :
    (∑ i, q i * penalty w m l (u i) (v i)) + variation q u v / 2 = m := by
  rw [LampLimit.variation,sum_div,← sum_add_distrib]
  calc
    _ = (∑ i, q i * major w l (u i) (v i)) / (2*m) := by
      rw [sum_div]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_div_assoc,← mul_add,local_gap b h m2,← mul_div_assoc]
    _ = _ := by rw [mean_major q u v f g d m2]; field_simp

end ClockNetwork.LampDeficit
