import Formal.ClockStationaryMark

/-!
Give marker i energy −a Eᵢ. On the encoded subspace this cancels the
entire preparation energy. The free Hamiltonian still acts unchanged.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Stationary
open Readout Resonance Register Offset Apparatus Grouped

variable {X I Y Z : Type} [Fintype X] [Fintype I] [Fintype Y] [Fintype Z]
variable {H P : Operator X}
variable {K F M : Operator X} {E : I → ℝ} (B : Bands K E)

open Witness Selection Monitor
def counter (E : I → ℝ) (a : ℝ) := paint (fun i => -(a*E i))
def joint (F K : Operator X) (E : I → ℝ) (a : ℝ) :=
  joined (F+(a:ℂ) • K) (counter E a)
variable (a : ℝ) (f : SymmetricOp F) (s : SymmetricOp K) (c : Commute F K)
include f

include s in
theorem herm : SymmetricOp (joint F K E a) := by
  apply joined_sym _ _ _ (paint_sym _)
  intro u v
  simp only [LinearMap.add_apply,LinearMap.smul_apply,dot_add_r,
    Universal.dot_plus,dot_scale_r,dot_scale_l,Complex.conj_ofReal,f u v,s u v]

include c
theorem intertwine (u : X → ℂ) : mark B (F u) = joint F K E a (mark B u) := by
  funext ⟨x,i⟩
  change B.part i (F u) x =
    (F+(a:ℂ) • K) (B.part i u) x + ((-(a*E i):ℝ):ℂ) * B.part i u x
  rw [commute_apply _ _ (B.commute F f c i),LinearMap.add_apply,LinearMap.smul_apply,
    Pi.add_apply,Pi.smul_apply,B.value,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
    Complex.ofReal_neg,Complex.ofReal_mul]
  ring

theorem stationary {e : ℝ} {u : X → ℂ} (h : Eigen F e u) :
    Eigen (joint F K E a) e (mark B u) := by
  rw [Eigen,← intertwine B a f c,h,map_smul]

include s in
theorem test_iff (m : Effect M) :
    (∃ T, Effect T ∧ Commute (joint F K E a) T ∧
      ∀ u, mean T (mark B u) = mean M u) ↔ Commute F M :=
  realizes_iff (mark B) f (herm a f s) (intertwine B a f c) m (isometry B)

end ClockNetwork.Stationary
