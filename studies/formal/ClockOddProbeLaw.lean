import Formal.ClockOddProbeTriple

/-!
The complex triangle on a short equally spaced triple identifies any two fixed centered energy laws. If the laws agree then the two responses agree for all real delays.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.OddProbe
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open OddLag (moment First mass)
open OddPeak (cosLevels harmonicSum Quiet)
open Real (cos sin arccos)
open scoped Real ComplexConjugate
open Filter Topology
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {p f θ : X → ℝ} {q g φ : Y → ℝ}
variable {k j n m : ℕ} {R : ℝ}
open UnitaryClock (Model)
variable {U : Mat X} {C : Model U} {x y : X → ℂ}
variable {a t : ℝ} {z w : ℂ}

theorem wave (h : OddLag.mass p f = OddLag.mass q g) (t : ℝ) :
    OddLag.wave p f t = OddLag.wave q g t := by
  let s := univ.image f ∪ univ.image g
  have b (i : X) (_ : i ∈ univ) : f i ∈ s := mem_union_left _ (mem_image_of_mem _ (mem_univ i))
  have c (i : Y) (_ : i ∈ univ) : g i ∈ s := mem_union_right _ (mem_image_of_mem _ (mem_univ i))
  have d := OddLag.collect p f (fun a => ToneRead.spin (a*t)) b
  rw [h,← OddLag.collect q g (fun a => ToneRead.spin (a*t)) c] at d
  simpa only [Complex.real_smul,OddLag.wave] using d

theorem identical (h : OddLag.mass p f = OddLag.mass q g) (t : ℝ) :
    probe p f t = probe q g t := by simp only [probe,wave h]

theorem separate (u : ∑ i, p i = 1) (v : ∑ i, q i = 1)
    (s : OddLag.Centered p f) (r : OddLag.Centered q g) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), probe p f t = probe q g t ↔ OddLag.mass p f = OddLag.mass q g := by
  by_cases h : OddLag.mass p f = OddLag.mass q g
  · exact Eventually.of_forall fun t => ⟨fun _ => h,fun _ => identical h t⟩
  obtain ⟨_,e⟩ := first h
  filter_upwards [visible e u v s r] with t b
  exact iff_of_false b h

theorem all_iff (u : ∑ i, p i = 1) (v : ∑ i, q i = 1)
    (s : OddLag.Centered p f) (r : OddLag.Centered q g) :
    (∀ t, probe p f t = probe q g t) ↔ OddLag.mass p f = OddLag.mass q g := by
  obtain ⟨t,a⟩ := (separate u v s r).exists
  exact ⟨fun e => a.mp (e t),identical⟩

theorem reversed (p f : X → ℝ) (t : ℝ) : probe p (-f) t = probe p f (-t) := by
  simp only [probe,OddLag.wave,Pi.neg_apply,neg_mul,mul_neg]

theorem triangle (p f : X → ℝ) (t : ℝ) :
    probe p (OddLag.center p f) t = OddPower.triangle p f 1 1 t := by
  rw [OddPower.triangle,one_mul,← OddLag.negative,OddLag.centered_wave _ f t,
    OddLag.centered_wave _ f (-((1+1)*t)),probe]
  have e : OddLag.phase p f t * OddLag.phase p f t * OddLag.phase p f (-((1+1)*t)) = 1 := by
    simp only [OddLag.phase,← ToneRead.add]
    rw [show OddLag.mean p f*t + OddLag.mean p f*t + OddLag.mean p f*(-((1+1)*t)) = 0 by ring]
    simp [ToneRead.spin,rotation]
  have g : -((1+1)*t) = -2*t := by ring
  rw [← g]
  linear_combination - OddLag.wave p (OddLag.center p f) t ^ 2 *
    OddLag.wave p (OddLag.center p f) (-((1+1)*t)) * e

end ClockNetwork.OddProbe
