import TorusAntiWickTensor
import TorusAntiWickPhysical

/-! # Cylindrical operators act on old modes tensored with the spectator identity -/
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

theorem split_occupation {ι κ : Type} (e : ι ↪ κ) (μ : Multiset κ) :
    ∃ (m : Multiset ι) (a : Multiset κ), m.map e + a = μ ∧ ∀ i, e i ∉ a := by
  classical
  let p (i : κ) := i ∈ Set.range e
  obtain ⟨m,hm⟩ := supported (μ.filter p) e fun _ hi => (Multiset.mem_filter.mp hi).2
  refine ⟨m,μ.filter (fun i => ¬p i),?_,fun i hi => ?_⟩
  · rw [hm,Multiset.filter_add_not]
  · exact (Multiset.mem_filter.mp hi).2 ⟨i,rfl⟩

variable {S T : Finset Site}

def cylinder (f : (Mode S → ℂ) → ℝ) (z : AllMode → ℂ) : ℝ := f (z ∘ embed S)

theorem cylinder_measurable {f : (Mode S → ℂ) → ℝ} (hf : Measurable f) :
    Measurable (cylinder f) := hf.comp (marginal (embed S)).measurable

theorem cylinder_bound {f : (Mode S → ℂ) → ℝ} {C : ℝ} (hC : ∀ z, |f z| ≤ C) :
    ∀ z, |cylinder f z| ≤ C := fun z => hC (z ∘ embed S)

theorem cylinder_invariant {f : (Mode S → ℂ) → ℝ}
    (hi : ∀ j : I, Invariant (TorusQuantum.component j) f) :
    ∀ j : I, Invariant (component j) (cylinder f) := by
  intro j t z
  have he : turn (component j) t z ∘ embed S =
      turn (TorusQuantum.component j) t (z ∘ embed S) := by
    funext i
    simp only [Function.comp_apply,turn,Bargmann.phase,component_embed]
  rw [cylinder,cylinder,he,hi j]

theorem cylinder_distance {f : (Mode S → ℂ) → ℝ} {g : (Mode T → ℂ) → ℝ}
    (k : S ⊆ T) {K : ℝ} (h : ∀ z, |f (z ∘ modeIn k) - g z| ≤ K) :
    ∀ z, |cylinder f z - cylinder g z| ≤ K := by
  intro z
  have he : (z ∘ embed T) ∘ modeIn k = z ∘ embed S := by
    funext i
    simp only [Function.comp_apply,embed_grow]
  simpa only [he] using h (z ∘ embed T)

variable (f : (Mode S → ℂ) → ℝ) (hf : Measurable f) {C : ℝ} (hC : ∀ z, |f z| ≤ C)
    (hi : ∀ j : I, Invariant (TorusQuantum.component j) f)

def cylinderOp : ↥neutral →L[ℂ] ↥neutral :=
  physical (cylinder f) (cylinder_measurable hf) (cylinder_bound hC) (cylinder_invariant hi)

theorem cylinder_physical_tensor (μ ν : Occ S) (a b : AllOcc)
    (ha : ∀ i, embed S i ∉ a) (hb : ∀ i, embed S i ∉ b)
    (hμ : momentum (μ.map (embed S) + a) = 0) (hν : momentum (ν.map (embed S) + b) = 0) :
    ⟪ket _ hμ,cylinderOp f hf hC hi (ket _ hν)⟫_ℂ =
      if a = b then AntiWick.matrix f μ ν else 0 := by
  rw [cylinderOp,physical_matrix]
  exact matrix_tensor (embed S) f hf μ ν a b ha hb

theorem cylinder_norm : ‖cylinderOp f hf hC hi‖ ≤ C := physical_norm _ _ _ _

theorem cylinder_compare (g : (Mode T → ℂ) → ℝ) (hg : Measurable g)
    {D : ℝ} (hD : ∀ z, |g z| ≤ D) (hj : ∀ j : I, Invariant (TorusQuantum.component j) g)
    (k : S ⊆ T) {K : ℝ} (h : ∀ z, |f (z ∘ modeIn k) - g z| ≤ K) :
    ‖cylinderOp f hf hC hi - cylinderOp g hg hD hj‖ ≤ K :=
  physical_distance _ _ _ _ _ _ _ _ (cylinder_distance k h)

#print axioms split_occupation
#print axioms cylinder_physical_tensor
#print axioms cylinder_compare

end ADM.Quantum.AntiWick.Infinite
