import Formal.ClockPhaseCircleResidual

/-!
A finite comparison principle at each rational kernel. Equality can be analysed before any integration.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.PhaseCircle
open Readout Resonance Register Offset Apparatus Grouped

open Real
open BandClock (node tick)
open scoped ComplexConjugate
variable {I J : Type} [Fintype I] [Fintype J]
variable {w a : I → ℝ} {z : ℝ} {m n k : ℕ} {x u t : ℝ}
variable {v b : J → ℝ}


structure Admissible (m : ℕ) (w a : I → ℝ) : Prop where
  weights : ∀ i, 0 ≤ w i
  moments : ∀ k, 0 < k → k < m → 0 ≤ moment w a k
  diagonal : ∑ i, w i ≤ (m:ℝ)*atom w a

structure Rule (m : ℕ) (v b : J → ℝ) : Prop where
  weights : ∀ j, 0 ≤ v j
  cancels : ∀ k, 0 < k → k < m → moment v b k = 0

def pole (w a : I → ℝ) (u : ℝ) :=
  ∑ i, w i / (u-cos (2*a i))

theorem split_pole (w a : I → ℝ) (u : ℝ) (m : ℕ) :
    kernel u m * pole w a u = test w a u m + residual w a u m := by
  simp only [pole,test,residual,divided,← sum_add_distrib,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem compare_pole (p : 0 < m) (g : Admissible m w a) (e : Rule m v b)
    (c : ∑ i, w i = ∑ j, v j) (h : 1 < u) :
    pole v b u ≤ pole w a u := by
  apply le_of_mul_le_mul_left _ (positive h.le p)
  rw [split_pole,split_pole]
  exact add_le_add (polynomial h p c g.moments e.cancels)
    (tail h c g.weights e.weights g.diagonal e.cancels)

def sample (x t : ℝ) := sin x ^ 2 / (t^2+sin x ^ 2)
def curve (w a : I → ℝ) (t : ℝ) := ∑ i, w i * sample (a i) t

theorem relation (w a : I → ℝ) (h : t ≠ 0) :
    curve w a t = ∑ i, w i - 2*t^2 * pole w a (1+2*t^2) := by
  simp only [curve,sample,pole,double,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  have q : 0 < t^2 + sin (a i)^2 := by positivity
  rw [show 1+2*t^2-(1-2*sin (a i)^2) = 2*(t^2+sin (a i)^2) by ring]
  field_simp
  ring

theorem at_scale (p : 0 < m) (g : Admissible m w a) (e : Rule m v b)
    (c : ∑ i, w i = ∑ j, v j) (h : t ≠ 0) :
    curve w a t ≤ curve v b t := by
  rw [relation _ _ h,relation _ _ h,c]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left
    (compare_pole p g e c (lt_add_of_pos_right _ (by positivity))) (by positivity)) _

end ClockNetwork.PhaseCircle
