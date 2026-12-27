import Formal.ClockOddBendCurve

/-!
Track a power of the total span exactly by factoring it from the imaginary part. A continuous quotient at span zero lets the split vary all the way to either endpoint.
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

def Factored (n : ℕ) (A : ℝ × ℝ → ℂ) (L : ℝ → ℝ) :=
  Continuous A ∧ ∃ q : ℝ × ℝ → ℝ, (∀ u, ContinuousAt q (0,u)) ∧
    (∀ u, q (0,u) = L u) ∧ ∀ z, (A z).im = q z * z.1^n

theorem mul (h : Factored n A R) (w : Factored n B L) :
    Factored n (fun z => A z * B z) (fun u => (A (0,u)).re * L u + R u * (B (0,u)).re) := by
  obtain ⟨a,p,t,r,h⟩ := h
  obtain ⟨b,q,v,s,w⟩ := w
  refine ⟨a.mul b,fun z => (A z).re * q z + p z * (B z).re,?_,?_,?_⟩
  · intro u
    exact ((Complex.continuous_re.comp a).continuousAt.mul (v u)).add
      ((t u).mul (Complex.continuous_re.comp b).continuousAt)
  · intro u
    simp only [s,r]
  intro z
  rw [Complex.mul_im,h,w]
  ring

theorem add (h : Factored n A R) (w : Factored n B L) :
    Factored n (fun z => A z + B z) (fun u => R u + L u) := by
  obtain ⟨a,p,t,r,h⟩ := h
  obtain ⟨b,q,v,s,w⟩ := w
  refine ⟨a.add b,fun z => p z + q z,fun u => (t u).add (v u),?_,?_⟩
  · intro u
    simp only [s,r]
  intro z
  rw [Complex.add_im,h,w,add_mul]

theorem sub (h : Factored n A R) (w : Factored n B L) :
    Factored n (fun z => A z - B z) (fun u => R u - L u) := by
  obtain ⟨a,p,t,r,h⟩ := h
  obtain ⟨b,q,v,s,w⟩ := w
  refine ⟨a.sub b,fun z => p z - q z,fun u => (t u).sub (v u),?_,?_⟩
  · intro u
    simp only [s,r]
  intro z
  rw [Complex.sub_im,h,w,sub_mul]

theorem conjugate (h : Factored n A L) :
    Factored n (fun z => conj (A z)) (fun u => -L u) := by
  obtain ⟨a,p,t,r,h⟩ := h
  exact ⟨continuous_star.comp a,fun z => -p z,fun u => (t u).neg,fun u => by simp only [r],
    fun z => by rw [Complex.conj_im,h,neg_mul]⟩

end ClockNetwork.OddBend
