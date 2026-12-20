import Formal.ClockOddLagWave

/-!
The relevant spectrum is the input's occupation law in the clock eigenbasis. Each overlap depends only on the difference of the real delay labels.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.OddLag
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open ToneRead (spin)
open scoped ComplexConjugate Matrix
variable {X I : Type} [Fintype X] [Fintype I]
variable {p q f g : X → ℝ} {s : Finset ℝ} {m n k : ℕ} {u v a t : ℝ}
open Filter Topology
open UnitaryClock (Model drive)
variable {U : Mat X} {C : Model U} {x : X → ℂ} {d : I → ℝ}

def weight (C : Model U) (x : X → ℂ) (i : X) : ℝ := Complex.normSq ((C.Vᴴ *ᵥ x) i)

theorem nonnegative (C : Model U) (x : X → ℂ) (i : X) : 0 ≤ weight C x i :=
  Complex.normSq_nonneg _

theorem normalized (C : Model U) (e : dot x x = 1) : ∑ i, weight C x i = 1 := by
  have h := (preserve (CycleMaximum.dual C.valid) x x).trans e
  rw [dot_self,Complex.ofReal_eq_one] at h
  exact h

theorem coordinate (C : Model U) (x : X → ℂ) (t : ℝ) (i : X) :
    (C.Vᴴ *ᵥ drive C t *ᵥ x) i = spin (C.F i*t) * (C.Vᴴ *ᵥ x) i := by
  rw [Matrix.mulVec_mulVec,UnitaryClock.transport,← Matrix.mulVec_mulVec,
    UnitaryClock.phases,Matrix.mulVec_diagonal]

theorem overlap (C : Model U) (x : X → ℂ) (u v : ℝ) :
    dot (drive C u *ᵥ x) (drive C v *ᵥ x) = wave (weight C x) C.F (v-u) := by
  rw [← preserve (CycleMaximum.dual C.valid),dot,wave]
  apply sum_congr rfl
  intro i _
  rw [coordinate,coordinate,map_mul,ToneRead.conj_spin,weight,
    Complex.normSq_eq_conj_mul_self,sub_eq_neg_add,mul_add,mul_neg,ToneRead.add]
  ring

omit [Fintype I] in
theorem dates (C : Model U) (x : X → ℂ) (d : I → ℝ) (i j : I) :
    dot (ShellSign.list C x d i) (ShellSign.list C x d j) =
      wave (weight C x) C.F (d j-d i) := overlap ..

end ClockNetwork.OddLag
