import Formal.ClockEventPair

/-!
A single uniform selector sees the variance of the
response along one line. Subtract any real center
before applying the rank-two bound.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Event
open Readout Resonance Register Offset Universal Tolerance

variable {d : ℕ} [NeZero d]

open scoped ComplexConjugate
variable (f : ZMod d → ℝ) (c : ℝ) (u : Source d)
def line (i : ZMod d) : ℂ := (1/(d:ℂ)) * ∑ j, ((f j - f i:ℝ):ℂ)*u j
def profile (i : ZMod d) := ((f i-c:ℝ):ℂ) * amp d
def square := (∑ i, (f i-c)^2)/(d:ℝ)
theorem profile_real :
    conj (dot (Offset.flat d) (profile f c)) = dot (Offset.flat d) (profile f c) := by
  simp only [dot,profile,Offset.flat,map_sum,map_mul,amp_real,Complex.conj_ofReal]
theorem profile_weight : weight (profile f c) = square f c := by
  simp only [weight,profile,map_mul,Complex.normSq_ofReal,amp_unit,square,sum_div,
    sq,mul_one_div]
theorem line_eq : pairMap (Offset.flat d) (profile f c) u = line f u := by
  funext i
  simp only [pairMap,profile,dot,Offset.flat,map_mul,amp_real,Complex.conj_ofReal,line,
    Pi.smul_apply,Pi.sub_apply,smul_eq_mul,sum_mul,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  simp only [Complex.ofReal_sub]
  linear_combination ((f j:ℂ)-f i)*u j * (amp_norm (d:=d))

theorem line_bound : weight (line f u) ≤ square f c * weight u := by
  rw [← line_eq f c,← profile_weight]
  exact pair_bound _ _ _ flat_unit (profile_real f c)

theorem half (g : ∀ i, f i ∈ Set.Icc (0:ℝ) 1) : square f (1/2) ≤ 1/4 := by
  have p : 0 < (d:ℝ) := by exact_mod_cast NeZero.pos d
  rw [square,div_le_iff₀ p]
  calc
    _ ≤ ∑ _ : ZMod d, (1:ℝ)/4 := by
      exact sum_le_sum fun i _ => by nlinarith [(g i).1,(g i).2]
    _ = _ := by rw [sum_const,card_univ,ZMod.card,nsmul_eq_mul,mul_comm]

end ClockNetwork.Event
