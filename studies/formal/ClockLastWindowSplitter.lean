import Formal.ClockLastWindowLine

/-!
The end relation has exactly one splitter parameter and one unit phase. At zero coupling the phase is free. At zero return it can be made real by the earlier choice of gauge.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LastWindow
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection SignWindow RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X : Type} [Fintype X] {U : Mat X} {x y : X → ℂ}
variable {a b : ℝ} {z w : ℂ} {n m i j k t d : ℕ}
variable {f g : ℕ → X → ℂ} {c : ℕ → ℂ}
open SignWindow (lag)
open LateSign (triangle echo)

structure Split (f : ℕ → X → ℂ) (t : ℕ) (a b : ℝ) (z : ℂ) : Prop where
  gap : Gap f t
  echo : lag f t = (a:ℂ)
  leak : 0 ≤ b
  norm : a^2+b^2=1
  unit : Complex.normSq z = 1
  edge : right f t a = z • left f t a
  endpoint : a = 0 ∨ b = 0 → conj z = z

theorem parameters (u : Orbit f) (g : Gap f t) (e : lag f t = (a:ℂ)) (p : 0 < t)
    (h : Fintype.card X ≤ t+1) (r : a = 0 → (lag f (t+1)).im = 0) :
    ∃ b z, Split f t a b z := by
  have j := (left_size u g e p).1
  have v := right_size u g e p
  have c : 0 ≤ 1-a^2 := by
    rw [dot_self,← Complex.ofReal_pow,← Complex.ofReal_one,← Complex.ofReal_sub] at j
    rw [← Complex.ofReal_injective j]
    exact sum_nonneg fun _ _ => Complex.normSq_nonneg _
  let b := Real.sqrt (1-a^2)
  have m : 0 ≤ b := Real.sqrt_nonneg _
  have y : b^2 = 1-a^2 := Real.sq_sqrt c
  have k : a^2+b^2 = 1 := by linarith
  have d : (b:ℂ)^2 = 1 - (a:ℂ)^2 := by exact_mod_cast y
  by_cases l : b = 0
  · rw [← d,l,Complex.ofReal_zero,zero_pow (by decide : 2 ≠ 0)] at j v
    exact ⟨b,1,g,e,m,k,map_one _,by rw [zero_vector v,zero_vector j,smul_zero],
      fun _ => map_one _⟩
  obtain ⟨z,fz,q⟩ := collinear u g e p h (by rw [← d]; exact pow_ne_zero _ (by exact_mod_cast l))
  refine ⟨b,z,g,e,m,k,fz,q,fun t₀ => ?_⟩
  have a₀ := t₀.resolve_right l
  have h₀ : lag f (t+1) = z := by
    simp only [right,left,a₀,Complex.ofReal_zero,zero_smul,sub_zero] at q
    rw [SignWindow.lag,q,dot_scale_r,u.normal,mul_one]
  have i := r a₀
  rw [h₀] at i
  exact Complex.ext (Complex.conj_re _) (by rw [Complex.conj_im,i,neg_zero])

theorem Split.next (s : Split f t a b z) :
    f (t+1) = (a:ℂ) • f 1 + z • (f 0 - (a:ℂ) • f t) := by
  rw [add_comm ((a:ℂ) • f 1)]
  exact sub_eq_iff_eq_add.mp s.edge

end ClockNetwork.LastWindow
