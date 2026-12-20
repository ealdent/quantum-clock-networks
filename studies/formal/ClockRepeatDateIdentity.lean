import Formal.ClockDateLimitBoundary

/-!
A finite group identity sufficient for a sharp measurement of the sign with one duplicate input. Use the regular convolution of two signed permutation functions.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.RepeatDate
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open BinarySign (op mat)
open UnitaryAverage (BasisChange Fixed Actions)
open CycleProbe (changeBasis)
open scoped ComplexConjugate Matrix
variable {X I : Type} [Fintype X] [Fintype I]
variable {U V A B : Mat X} {x y : X → ℂ} {F G : I → X → ℂ}
local instance (priority := 2000) (I X : Type) : DecidableEq (I → X) :=
  fun i j => Classical.propDecidable (i=j)
variable {R : Mat (I → X)} {i j : I}
variable {T : Operator (I → X)}
variable {r s u v : (I → X) → ℂ} {p q : Equiv.Perm I}
open PortAverage
variable {c : ℝ} {h d : Equiv.Perm I → ℂ}

def conv (h d : Equiv.Perm I → ℂ) (k : Equiv.Perm I) := ∑ p, h p * d (p⁻¹*k)

structure Rule (h d : Equiv.Perm I → ℂ) : Prop where
  real : ∀ p, conj (h p) = h p
  even : ∀ p, conj (d p) = d p
  odd : ∀ p, h p⁻¹ = -h p
  square : conv h h = d
  cube : ∀ p, conv d h p = -32*h p
  size : weight h = 8
  cost : weight d = 256

def Pattern (F G : I → X → ℂ) (h : Equiv.Perm I → ℂ) (c : ℝ) :=
  ∀ p, input F G p = (2*Complex.I*(c:ℂ))*h p

theorem squares (a : Rule h d) : ∑ p, h p * h p = 8 := by
  have e := dot_self h
  rw [a.size] at e
  simpa only [dot,a.real,Complex.ofReal_ofNat] using e

theorem transport (σ : MulAut (Equiv.Perm I)) (h d : Equiv.Perm I → ℂ) :
    conv (h ∘ σ) (d ∘ σ) = conv h d ∘ σ := by
  funext p
  rw [Function.comp_apply,conv,conv,← Equiv.sum_comp σ.toEquiv
    (fun q => h q * d (q⁻¹ * σ p))]
  refine sum_congr rfl fun q _ => ?_
  simp only [Function.comp_apply,map_mul,map_inv]
  rfl

theorem Rule.relabel (a : Rule h d) (σ : MulAut (Equiv.Perm I)) :
    Rule (h ∘ σ) (d ∘ σ) := by
  refine ⟨fun p => a.real _,fun p => a.even _,fun p => ?_,?_,fun p => ?_,?_,?_⟩
  · simp only [Function.comp_apply,map_inv,a.odd]
  · rw [transport,a.square]
  · rw [transport,Function.comp_apply,Function.comp_apply,a.cube]
  · exact (Equiv.sum_comp σ.toEquiv (fun p => Complex.normSq (h p))).trans a.size
  exact (Equiv.sum_comp σ.toEquiv (fun p => Complex.normSq (d p))).trans a.cost

theorem Pattern.relabel {σ : Equiv.Perm I} (a : Pattern (F ∘ σ) (G ∘ σ) h c) :
    Pattern F G (h ∘ (MulAut.conj σ).symm) c := by
  intro p
  obtain ⟨k,rfl⟩ := (MulAut.conj σ).surjective p
  rw [Function.comp_apply,MulEquiv.symm_apply_apply,loops,SparseCycle.change,SparseCycle.change]
  exact (loops k _ _).symm.trans (a k)

end ClockNetwork.RepeatDate
