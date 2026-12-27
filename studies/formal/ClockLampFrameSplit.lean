import Formal.ClockLampFrameCore

/-!
Split one complex amplitude into two. A fair sign makes the
two phases uncorrelated and the same weighted sum holds on
each individual outcome, even if a coefficient vanishes.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampFrame
open Readout Resonance Register Offset Apparatus Grouped

open scoped ComplexConjugate
open LampLimit
variable {A B I : Type} [Fintype A] [Fintype B] [Fintype I]

def fair : Draw Bool where
  prob _ := 1/2
  positive _ := by norm_num
  total := by norm_num

theorem split (x y : ℂ) :
    ∃ (a b : Bool → ℂ) (z : ℂ), (∀ i, Complex.normSq (a i) = 1) ∧
      (∀ i, Complex.normSq (b i) = 1) ∧
      fair.avg (fun i => a i * conj (b i)) = 0 ∧ ∀ i, x*a i + y*b i = z := by
  obtain ⟨d,h,e⟩ := direction (x*conj y) 0
  have l : (x*conj (y*d)).re = 0 := by rw [map_mul,← mul_assoc,e,zero_mul,Complex.zero_re]
  have r : ‖x-y*d‖ = ‖x+y*d‖ := by
    have j : Complex.normSq (x-y*d) = Complex.normSq (x+y*d) := by
      rw [Complex.normSq_add,Complex.normSq_sub,l]
      ring
    simp only [Complex.norm_def,j]
  obtain ⟨u,m,k⟩ := align (x+y*d)
  obtain ⟨v,n,f⟩ := align (x-y*d)
  let a := fun i : Bool => if i then conj u else conj v
  let b := fun i : Bool => if i then d*conj u else -d*conj v
  refine ⟨a,b,‖x+y*d‖,?_,?_,?_,?_⟩
  · intro i
    cases i <;> simp [a,Complex.normSq_conj,m,n]
  · intro i
    cases i <;> simp [b,Complex.normSq_mul,Complex.normSq_conj,m,n,h]
  · have p : conj u * u = 1 := by rw [mul_comm,Complex.mul_conj,m,Complex.ofReal_one]
    have q : conj v * v = 1 := by rw [mul_comm,Complex.mul_conj,n,Complex.ofReal_one]
    simp [fair,Draw.avg,a,b]
    linear_combination conj d/2*p - conj d/2*q
  intro i
  cases i
  · simp [a,b]
    rw [r] at f
    linear_combination f
  simp [a,b]
  linear_combination k

end ClockNetwork.LampFrame
