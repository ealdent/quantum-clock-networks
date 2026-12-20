import Formal.ClockRayFrameLaplacian

/-!
An all-ones vector on a nonempty subset gives an explicit singularity. Transfer the determinant, even when some overlaps vanish.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.RayFrame
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate ComplexOrder MatrixOrder Matrix
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {U V : Mat X} {v w x : X → ℂ} {a b : ℂ}
variable {f g : Y → X → ℂ} {c : Y → ℂ}
variable {s : Finset Y} {i j : Y}

theorem singular (s : Finset Y) (q : s.Nonempty) (f : Y → X → ℂ) :
    (lap s f f).det = 0 := by
  let d (i : Y) : ℂ := if i ∈ s then 1 else 0
  refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨d,?_,?_⟩
  · intro h
    obtain ⟨i,p⟩ := q
    simpa [d,p] using congrFun h i
  funext i
  rw [equation]
  by_cases e : i ∈ s
  · simp only [degree,e,if_true,d,mul_one,Complex.ofReal_sum,Pi.zero_apply,
      sub_eq_zero]
    apply sum_congr rfl
    intro j p
    simp [p,Complex.normSq_eq_conj_mul_self]
  simp [degree,e,d]

theorem harmonic (h : lap s f g *ᵥ c = 0) (k : i ∈ s) :
    ∑ j ∈ s, conj (dot (f i) (f j)) * dot (g i) (g j) * c j =
      (degree s f i : ℂ) * c i := by
  have a := congrFun h i
  rw [equation,if_pos k,Pi.zero_apply,sub_eq_zero] at a
  exact a.symm

theorem supported (h : lap s f g *ᵥ c = 0) (e : c ≠ 0) :
    ∃ i ∈ s, c i ≠ 0 := by
  by_contra! z
  apply e
  funext i
  by_cases a : i ∈ s
  · exact z _ a
  simpa [equation,degree,a] using congrFun h i

theorem kernel (u : Normal f) (v : Normal g) (h : ∀ p, loopValue p f = loopValue p g)
    (q : s.Nonempty) : ∃ c : Y → ℂ, (∃ i ∈ s, c i ≠ 0) ∧ lap s f g *ᵥ c = 0 := by
  have d := (same_det u v h s).symm.trans (singular s q f)
  obtain ⟨c,e,p⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr d
  exact ⟨c,supported p e,p⟩

end ClockNetwork.RayFrame
