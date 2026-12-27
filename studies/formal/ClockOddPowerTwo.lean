import Formal.ClockOddPowerCriterion

/-!
Repeating one or two dates can never give a uniform advantage. Even if their overlap vanishes, a single relative column phase aligns the two Gram matrices.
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

theorem rotate (z : ℂ) : ∃ c, Complex.normSq c = 1 ∧ z = c * conj z := by
  by_cases h : z=0
  · exact ⟨1,by simp,by simp [h]⟩
  refine ⟨z / conj z,?_,(div_mul_cancel₀ z (by simpa using h)).symm⟩
  rw [Complex.normSq_div,Complex.normSq_conj,div_self (Complex.normSq_pos.mpr h).ne']

theorem two (C : Model U) (e : dot x x = 1) (a b : ℝ) (l : ∀ i, d i=a ∨ d i=b) :
    ¬ ShellSign.Detectable C x d (-d) := by
  rw [ShellSign.detectable C e]
  obtain ⟨c,h,w⟩ := rotate (OddLag.wave (OddLag.weight C x) C.F (b-a))
  let g := fun i => if d i = a then (1 : ℂ) else c
  apply RayFrame.excludes
  apply RayFrame.align (c:=g)
  constructor
  · intro i
    unfold g
    split <;> simp [h]
  intro i j
  rw [OddLag.dates,OddLag.dates,Pi.neg_apply,Pi.neg_apply,neg_sub_neg]
  unfold g
  by_cases s : d i=a
  · rw [if_pos s,s]
    by_cases r : d j=a
    · rw [if_pos r,r,map_one,mul_one,one_mul]
    rw [if_neg r,(l j).resolve_left r,map_one,one_mul,← neg_sub b a,OddLag.negative]
    exact w
  rw [if_neg s,(l i).resolve_left s]
  by_cases r : d j=a
  · rw [if_pos r,r,mul_one,← neg_sub (b) (a),OddLag.negative]
    simpa only [map_mul,starRingEnd_self_apply] using congrArg (starRingEnd ℂ) w
  rw [if_neg r,(l j).resolve_left r,← Complex.normSq_eq_conj_mul_self,h,Complex.ofReal_one,
    one_mul]

def Ordered (d : I → ℝ) := ∃ i j k, d i < d j ∧ d j < d k

theorem required (e : dot x x = 1) (h : ShellSign.Detectable C x d (-d)) : Ordered d := by
  by_contra b
  by_cases w : ∃ i j, d i < d j
  · obtain ⟨i,j,r⟩ := w
    refine two C e (d i) (d j) ?_ h
    intro z
    rcases lt_trichotomy (d z) (d i) with t|t|t
    · exact (b ⟨z,i,j,t,r⟩).elim
    · exact Or.inl t
    rcases lt_trichotomy (d z) (d j) with a|a|a
    · exact (b ⟨i,z,j,t,a⟩).elim
    · exact Or.inr a
    exact (b ⟨i,j,z,r,a⟩).elim
  push_neg at w
  rcases isEmpty_or_nonempty I with r|r
  · exact two C e 0 0 (fun i => isEmptyElim i) h
  obtain ⟨i⟩ := r
  exact two C e (d i) 0 (fun j => Or.inl (le_antisymm (w i j) (w j i))) h

end ClockNetwork.OddPower
