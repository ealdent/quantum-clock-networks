import Formal.ClockOddPowerRescale

/-!
Leading imaginary coefficients add for products with unit constant term. This gives the first possible response of any permutation experiment, including degenerate date lists.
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
variable {A B : ℝ → ℂ} {b : ℝ}

structure Signal (m : ℕ) (A : ℝ → ℂ) (a : ℝ) : Prop where
  start : Tendsto A (𝓝[>] 0) (𝓝 1)
  value : Tendsto (fun t : ℝ => (A t).im / t^m) (𝓝[>] 0) (𝓝 a)

theorem one (m : ℕ) : Signal m (fun _ => 1) 0 := by
  exact ⟨tendsto_const_nhds,by simp⟩

theorem term_signal (h : First p f k) (w : ∑ i, p i = 1) (a : ℝ) :
    Signal (2*k+1) (fun t => OddLag.wave p f (a*t)) (scale p f k * a^(2*k+1)) :=
  ⟨wave_limit f w a,rescale h w a⟩

theorem re (h : Signal m A a) : Tendsto (fun t => (A t).re) (𝓝[>] 0) (𝓝 1) :=
  (Complex.continuous_re.tendsto _).comp h.start

theorem mul (h : Signal m A a) (g : Signal m B b) :
    Signal m (fun t => A t * B t) (a+b) := by
  refine ⟨by simpa using h.start.mul g.start,?_⟩
  have e := (h.value.mul (re g)).add ((re h).mul g.value)
  simp only [mul_one,one_mul] at e
  refine e.congr' (Eventually.of_forall fun t => ?_)
  simp only [Complex.mul_im]
  ring

theorem conjugate (h : Signal m A a) : Signal m (fun t => conj (A t)) (-a) := by
  refine ⟨?_,?_⟩
  · simpa [Function.comp_def] using (continuous_star.continuousAt.tendsto.comp h.start)
  simpa only [Complex.conj_im,neg_div] using h.value.neg

omit [Fintype I] in
theorem product (s : Finset I) (F : I → ℝ → ℂ) (c : I → ℝ) (h : ∀ i, Signal m (F i) (c i)) :
    Signal m (fun t => ∏ i ∈ s, F i t) (∑ i ∈ s, c i) := by
  induction s using Finset.induction_on with
  | empty => simpa only [prod_empty,sum_empty] using one m
  | @insert i s p ih =>
    simp only [prod_insert p,sum_insert p]
    exact mul (h i) ih

end ClockNetwork.OddPower
