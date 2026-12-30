import TorusAntiWickMonomial
import TorusQuantumGrow

/-! # The full set of torus sites and the signed translation charge -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite
open Filter MeasureTheory Set
open scoped Topology Real BigOperators ComplexConjugate InnerProductSpace ENNReal
open Bargmann (coherentCoeff mono weight weight_pos)
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 2500
set_option maxHeartbeats 900000

open ProbabilityTheory

open TorusSpace Wheeler
open LatticeCharge (Site)
open TorusQuantum (Mode Occ modeIn)

/-- Shears and both circular signs of each polarized wave. -/
abbrev AllMode := Fin 5 ⊕ (Site × Bool)

def embed (S : Finset Site) : Mode S ↪ AllMode :=
  (Function.Embedding.refl (Fin 5)).sumMap
    ((Function.Embedding.subtype (· ∈ S)).prodMap (Function.Embedding.refl Bool))

variable {S T : Finset Site}

@[simp] theorem embed_hom (i : Fin 5) : embed S (.inl i) = .inl i := rfl
@[simp] theorem embed_wave (i : ↥S) (d : Bool) : embed S (.inr (i,d)) = .inr (i.val,d) := rfl

@[simp] theorem embed_grow (k : S ⊆ T) (i : Mode S) : embed T (modeIn k i) = embed S i := by
  cases i <;> rfl

def component (j : I) : AllMode → ℝ :=
  Sum.elim (fun _ => 0) fun i => if i.2 then i.1.1.val j else -(i.1.1.val j : ℝ)

def momentum (μ : Multiset AllMode) : Vec ℝ := fun j => (μ.map (component j)).sum

@[simp] theorem component_embed (j : I) (i : Mode S) :
    component j (embed S i) = TorusQuantum.component j i := by cases i <;> rfl

@[simp] theorem momentum_embed (μ : Occ S) :
    momentum (μ.map (embed S)) = TorusQuantum.momentum μ := by
  funext j
  simp only [momentum,TorusQuantum.momentum,Multiset.map_map,Function.comp_def,component_embed]

theorem matrix_embed (f : (Mode S → ℂ) → ℝ) (hf : Measurable f) (μ ν : Occ S) :
    matrix (fun z => f (z ∘ embed S)) (μ.map (embed S)) (ν.map (embed S)) =
      AntiWick.matrix f μ ν := by
  rw [matrix_marginal _ _ hf,matrix_finite]

theorem allMode_countable : Countable AllMode := by unfold AllMode; infer_instance

#print axioms embed_grow
#print axioms momentum_embed
#print axioms matrix_embed

end ADM.Quantum.AntiWick.Infinite
