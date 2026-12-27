import Formal.ClockSparseCycleSupport

/-!
The standard interference experiment and a cubic Fourier sector reach the two upper bounds. Both conserve every common additive energy.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.SparseCycle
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
variable {S : ℝ}


open CycleProbe (omega)
open FiveDates (sector)

theorem orient {b c : ℝ} (f : Normal F) (g : Normal G) (h : Fits T)
    (s : ∀ U, BasisChange U → RayFrame.chance T F G U = 1/2 + b/c) :
    ∃ M, Fits M ∧ ∀ U, BasisChange U → RayFrame.chance M F G U = 1/2 + |b|/c := by
  rcases le_total 0 b with y|y
  · exact ⟨T,h,fun U k => by rw [abs_of_nonneg y,s U k]⟩
  refine ⟨1-T,⟨Abstain.complement h.1,fun A => OddMeter.negative (h.2 A)⟩,fun U k => ?_⟩
  have e : RayFrame.chance (1-T) F G U = 1 - RayFrame.chance T F G U := by
    unfold RayFrame.chance RayFrame.rate RayFrame.read
    rw [Epoch.other (RayFrame.prepared f k),Epoch.other (RayFrame.prepared g k)]
    ring
  rw [e,s U k,abs_of_nonpos y]
  ring

theorem interference (f : Normal F) (g : Normal G) (k : Mirror F G) (p : Equiv.Perm I) :
    ∃ M, Fits M ∧ ∀ U, BasisChange U →
      RayFrame.chance M F G U = 1/2 + amplitude F p / 2 := by
  have v : Complex.normSq (-Complex.I) = 1 := by simp
  have a : Fits (detector (shuffle X p) (-Complex.I)) :=
    ⟨legal (moves X p) v,fun L => conserving L p _⟩
  apply orient (b:=(loopValue p F).im) f g a
  intro U h
  rw [offset f g h,reflected k]
  simp only [Complex.mul_re,Complex.neg_re,Complex.neg_im,Complex.I_re,Complex.I_im,
    Complex.sub_im,Complex.conj_im]
  ring

theorem rotation (f : Normal F) (g : Normal G) (k : Mirror F G) (h : p*p*p=1) :
    ∃ M, Fits M ∧ ∀ U, BasisChange U →
      RayFrame.chance M F G U = 1/2 + amplitude F p / Real.sqrt 3 := by
  have e := FiveDates.third X (p:=p) (fun i => DFunLike.congr_fun h i)
  have c : Fits (op (sector (shuffle X p) (conj omega))) := by
    refine ⟨FiveDates.nonnegative e CycleProbe.other,fun L => ?_⟩
    rw [BinarySign.matrix]
    exact FiveDates.conserved (Epoch.diagonal_law (RayFrame.fixed L p)) _
  apply orient (b:=(loopValue p F).im) f g c
  intro U u
  rw [RayFrame.chance,RayFrame.rate,RayFrame.read,RayFrame.read,RayFrame.combine,RayFrame.combine,
    prob_ray,prob_ray,FiveDates.response e,FiveDates.response e,
    tensor_weight (still f u),tensor_weight (still g u),
    FiveDates.phase,FiveDates.phase,RayFrame.overlap,RayFrame.overlap,invariant u,invariant u,reflected k]
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im,omega]
  have l := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  field_simp
  linear_combination 2 * (loopValue p F).im * l

end ClockNetwork.SparseCycle
