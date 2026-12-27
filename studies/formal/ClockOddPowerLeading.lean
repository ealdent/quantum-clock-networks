import Formal.ClockOddPowerTerms

/-!
Extract the leading imaginary coefficient, retaining a rigorous little-o remainder for arbitrary finite weights and levels.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.OddPower
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open ToneRead (spin)
open scoped ComplexConjugate Matrix
variable {X I : Type} [Fintype X] [Fintype I]
variable {p q f g : X → ℝ} {s : Finset ℝ} {m n k : ℕ} {u v a t : ℝ}
open Filter Topology
open UnitaryClock (Model drive)
variable {U : Mat X} {C : Model U} {x : X → ℂ} {d : I → ℝ}
open OddLag (center mean moment wave First Centered Balanced)
open Asymptotics

theorem vanished (h : First p f k) (b : n < 2*k+1) (t : ℝ) : (term p f t n).im = 0 := by
  rcases Nat.even_or_odd n with ⟨j,rfl⟩|⟨j,rfl⟩
  · rw [← two_mul,even]
  rw [odd,scale,h.vanish _ (by omega),mul_zero,zero_div,zero_mul]

theorem imaginary (h : First p f k) (t : ℝ) :
    (polynomial p f (2*k+1) t).im = scale p f k * t^(2*k+1) := by
  rw [terms,Complex.im_sum,sum_range_succ,odd,sum_eq_zero (fun j b =>
    vanished h (mem_range.mp b) t),zero_add]

theorem real_den (z : ℂ) (r : ℝ) : (z/(r:ℂ)).im = z.im/r := by
  rw [div_eq_mul_inv,← Complex.ofReal_inv,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,zero_add,div_eq_mul_inv]

theorem leading (h : First p f k) :
    Tendsto (fun t : ℝ => (OddLag.wave p f t).im / t^(2*k+1)) (𝓝[>] 0) (𝓝 (scale p f k)) := by
  have e := (Complex.continuous_im.tendsto _).comp (error p f (2*k+1))
  simp only [Function.comp_def,Complex.zero_im,← Complex.ofReal_pow,real_den,
    Complex.sub_im,imaginary h] at e
  have b := (e.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)))).add_const (scale p f k)
  rw [zero_add] at b
  refine b.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t p
  have u : 0 < t := p
  field_simp
  ring

end ClockNetwork.OddPower
