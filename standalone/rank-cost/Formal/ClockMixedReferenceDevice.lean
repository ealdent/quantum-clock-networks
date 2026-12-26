import Formal.ClockMixedReferenceIsometry
import Formal.ClockMixedReferenceProduct

/-!
A mixed reference is independent of the system. It has a trace-one
positive matrix and an arbitrary Hermitian Hamiltonian. The measured
joint effect commutes exactly with the additive Hamiltonian.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.MixedReference
open Readout Resonance Register Offset Apparatus Grouped

open Selection Witness BinaryStates
open scoped ComplexOrder MatrixOrder Kronecker
variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
variable {H P : Operator X} {K : Operator Y} {E : I → ℝ}

structure Device (H : Operator X) (Y : Type) [Fintype Y] where
  law : Operator Y
  herm : SymmetricOp law
  σ : Mat Y
  valid : State σ
  T : Operator (X × Y)
  effect : Effect T
  conserve : Commute (joined H law) T

def Device.yes (D : Device H Y) (ρ : Mat X) := probability D.T (ρ ⊗ₖ D.σ)

def lift (A : Challenge.Reader H Y) : Device H Y where
  law := A.r.law
  herm := A.r.herm
  σ := ray A.r.state
  valid := ⟨ray_psd _,by rw [trace_ray,A.r.normalized,Complex.ofReal_one]⟩
  T := A.T
  effect := A.effect
  conserve := A.conserve

theorem lift_yes (A : Challenge.Reader H Y) {ρ : Mat X} (p : ρ.PosSemidef) :
    (lift A).yes ρ = probability (induced A) ρ := pure A p

variable (A : Challenge.Reader H Y) (s : SymmetricOp H) (q : Reference I)
    (V : Compressed.Copy q A.r)
include s in
def along : Challenge.Reader H I where
  r := q
  T := pullback (visit 1 V.map) A.T
  effect := pulled_effect _ _ V.together A.effect
  conserve := pulled_commutes _ _ _ _ (joined_sym _ _ s q.herm)
    (joined_sym _ _ s A.r.herm) (V.preserve H) A.conserve

theorem along_yes (x : X → ℂ) : (along A s q V).yes x = A.yes x := by
  change mean (pullback (visit 1 V.map) A.T) (product x q.state) = _
  rw [mean,pull_form,visit_product,Module.End.one_apply,V.state]
  rfl

end ClockNetwork.MixedReference
