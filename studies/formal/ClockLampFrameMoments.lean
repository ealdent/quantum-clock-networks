import Formal.ClockLampFrameDirection

/-!
The same two samples realize two specified unit phases, with
a prescribed cross moment. All first and second moments are exact.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampFrame
open Readout Resonance Register Offset Apparatus Grouped

open scoped ComplexConjugate
open LampLimit
variable {A B I : Type} [Fintype A] [Fintype B] [Fintype I]

variable (p : Draw A) (s : A → ℝ)

theorem linear (m : p.real s = 0) (x l : ℂ) :
    p.avg (fun i => x + (s i:ℂ)*l) = x := by
  have h := congrArg Complex.ofReal m
  rw [Draw.ofReal,Complex.ofReal_zero] at h
  simp only [Draw.add,Draw.const,mul_comm _ l,Draw.scale,h,mul_zero,add_zero]

theorem cross (m : p.real s = 0) (t : p.real (fun i => s i ^ 2) = 1)
    (x y l k a : ℂ) (h : Complex.normSq a = 1) :
    p.avg (fun i => (x+(s i:ℂ)*(a*l)) * conj (y+(s i:ℂ)*(a*k))) = x*conj y + l*conj k := by
  have g := congrArg Complex.ofReal t
  rw [Draw.ofReal,Complex.ofReal_one] at g
  have e (i : A) : (x+(s i:ℂ)*(a*l)) * conj (y+(s i:ℂ)*(a*k)) =
      (x*conj y + (s i:ℂ)*(x*conj (a*k)+a*l*conj y)) +
        (l*conj k)*((s i ^ 2:ℝ):ℂ) := by
    have j : a*conj a = 1 := by rw [Complex.mul_conj,h,Complex.ofReal_one]
    simp only [map_add,map_mul,Complex.conj_ofReal,Complex.ofReal_pow]
    linear_combination (s i:ℂ)^2*l*conj k*j
  simp only [e]
  rw [Draw.add,linear p s m,Draw.scale,g,mul_one]

theorem realize (x y l k : ℂ) (f : Complex.normSq x + Complex.normSq l = 1)
    (g : Complex.normSq y + Complex.normSq k = 1) :
    ∃ (q : Draw Bool) (z w : Bool → ℂ),
      (∀ i, Complex.normSq (z i) = 1) ∧ (∀ i, Complex.normSq (w i) = 1) ∧
      q.avg z = x ∧ q.avg w = y ∧ q.avg (fun i => z i * conj (w i)) = x*conj y + l*conj k := by
  obtain ⟨a,h,e⟩ := direction (x/l) (y/k)
  obtain ⟨q,r,u,v,d⟩ := chord (y/k*conj a).re
  exact ⟨q,fun i => x+(r i:ℂ)*(a*l),fun i => y+(r i:ℂ)*(a*k),
    fun i => on_circle f h (u i) e,fun i => on_circle g h (u i) rfl,
    linear q r v _ _,linear q r v _ _,cross q r v d x y l k a h⟩

end ClockNetwork.LampFrame
