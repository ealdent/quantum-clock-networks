import TorusOsgoodFock
import TorusOsgoodOperator
import TorusAntiWickPhysical

/-! # Conditional correspondence in the charge-zero sector of the full tower -/
noncomputable section
namespace ADM.Quantum.Osgood
open Filter Set MeasureTheory
open scoped Topology
open Real (log exp)
variable {D C T A x y : ℝ}

open AntiWick (Fock)
open AntiWick.Infinite (analyze law resolution_sq operator operator_sub operator_norm
  operator_selfAdjoint operator_const diagonal diagonal_integrable operator_square)
open scoped InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 2500
set_option maxHeartbeats 720000
variable {κ : Type} [DecidableEq κ]

open AntiWick (Invariant)
open AntiWick.Infinite (AllMode neutral physical component)

/-- A bounded physical readout, with all three translation symmetries. -/
structure Detector extends Probe AllMode where
  invariant : ∀ i : Fin 3, Invariant (AntiWick.Infinite.component i) value

def Detector.act (F : Detector) : ↥neutral →L[ℂ] ↥neutral :=
  physical F.value F.measurable F.bounded F.invariant

abbrev Hamiltonian := ℝ → ↥neutral →L[ℂ] ↥neutral

def measureOp (F : ℝ → Detector) : Hamiltonian := fun t => (F t).act

variable {ι θ : Type} {L : Filter ι} {l : Filter θ} [NeBot l]
  {v : ι → ℝ → ↥neutral} {K : ι → Hamiltonian} {hbar : ι → ℝ}
  {F G U : ι → ℝ → Detector} {a b c : θ → ℝ} {α : ι → ℝ → ℝ} {M : ℝ}

/-- Operator estimates, the pointwise classical transport inequality,
and concentration only at time zero imply concentration on the interval. -/
theorem physical_propagate (hD : 0 < D) (hc : 0 ≤ C)
    (ha : Tendsto a l (𝓝 0)) (hb : Tendsto b l (𝓝 0)) (hh : Tendsto hbar L (𝓝 0))
    (hp : ∀ᶠ j in L, Schrodinger T (hbar j) (K j) (v j))
    (he : ∀ n, ∀ᶠ j in L, ∃ B R, Estimate T (hbar j) (a n) (b n + c n*hbar j)
      (v j) (K j) (measureOp (F j)) (measureOp (G j)) B R)
    (hs : ∀ᶠ j in L, ∀ t, |t| ≤ T →
      (∀ z, 0 ≤ (F j t).value z) ∧
      ∀ z, |(G j t).value z| ≤ C * phi D ((F j t).value z))
    (hi : Tendsto (fun j => expect (F j 0).act (v j 0)) L (𝓝 0)) :
    UniformZero L T (fun j => observable (v j) (measureOp (F j))) := by
  have hbal := operator_limit ha hb hh hp he
  refine quantum_propagate (v:=fun j t => (v j t).val) (F:=fun j t => (F j t).toProbe)
    (G:=fun j t => (G j t).toProbe) hD hc ?_ hi hbal
  filter_upwards [hp,hs] with j hj hsj t ht
  exact ⟨hj.norm_le ht,hsj t ht⟩

theorem physical_readout
    (hp : ∀ᶠ j in L, Schrodinger T (hbar j) (K j) (v j))
    (he : UniformZero L T (fun j => observable (v j) (measureOp (F j))))
    (hb : ∀ᶠ j in L, ∀ t, |t| ≤ T →
      (∀ z, 0 ≤ (F j t).value z) ∧ ∀ z, |(U j t).value z - α j t| ≤ M)
    (hc : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ j in L, ∀ t, |t| ≤ T →
      ∀ z, (F j t).value z < δ → |(U j t).value z - α j t| ≤ ε) :
    UniformZero L T (fun j t => ‖(U j t).act (v j t) - (α j t:ℂ) • v j t‖) := by
  refine quantum_readout (v:=fun j t => (v j t).val) (F:=fun j t => (F j t).toProbe)
    (U:=fun j t => (U j t).toProbe) (M:=M) (a:=α) he ?_ hc
  filter_upwards [hp,hb] with j hj hbj t ht
  exact ⟨hj.norm_le ht,hbj t ht⟩

/-- The Heisenberg form when a unitary propagator realizing the path is given. -/
theorem physical_pullback (W : ι → ℝ → ↥neutral ≃ₗᵢ[ℂ] ↥neutral)
    (hw : ∀ᶠ j in L, ∀ t, |t| ≤ T → W j t (v j 0) = v j t)
    (he : UniformZero L T (fun j t => ‖(U j t).act (v j t) - (α j t:ℂ) • v j t‖)) :
    UniformZero L T (fun j t =>
      ‖(W j t).symm ((U j t).act (W j t (v j 0))) - (α j t:ℂ) • v j 0‖) := by
  intro ε hε
  filter_upwards [hw,he ε hε] with j hj hEj t ht
  rw [← (W j t).norm_map,map_sub,LinearIsometryEquiv.apply_symm_apply,map_smul,hj t ht]
  exact hEj t ht

#print axioms physical_propagate
#print axioms physical_readout
#print axioms physical_pullback
end ADM.Quantum.Osgood
