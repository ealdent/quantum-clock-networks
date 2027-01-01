import TensorCubicMatrixBound
import TensorCubicPulse
import DeSitterWick
import DeSitterWickParity
import ParityCayley

/-! # A self-adjoint realization of the integrated Einstein cubic on the translation-fixed space -/
noncomputable section
namespace ADM.Quantum.HJ.TensorCubic
open Filter Set Flow RadialTT
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

open Flow.DeSitter Flow.DeSitter.Torus ADM.Gowdy ADM.Gowdy.Operator.Spectrum
open scoped InnerProductSpace
variable {c k : ℝ}

open TorusSpace LatticeTT EinsteinVertex
open TensorForm (Ray Forward forward_ne)
open LocalHessian (sine phase sine_eval)

namespace Window
open scoped ContDiff
variable {s t : ℝ} {f : ℝ → ℂ}

open Wick
open scoped ComplexConjugate

theorem Bump.matrix_rapid (h : Bump s t f) (hc : c ≠ 0) (e : Catalog) :
    Wick.Rapid e (matrix e s t c f) := by
  intro m
  obtain ⟨C,hC,b⟩ := h.channel_bound hc m
  exact ⟨C,hC,fun g j M hM hl => b g.val j M hM hl⟩

structure Drive (s t c : ℝ) (f : ℝ → ℂ) : Prop extends Bump s t f where
  ne : c ≠ 0
  real : ∀ r, conj (f r) = f r

namespace Drive
variable (h : Drive s t c f) (e : Catalog) (u : ℝ)

include h in
theorem symmetry : Hermitian e (matrix e s t c f) :=
  hermitian e s t c f h.real

abbrev bare := Wick.operator e c u (matrix e s t c f) (h.decay_matrix h.ne e)

abbrev closed := Wick.closedOp e c u (matrix e s t c f) (h.decay_matrix h.ne e)

theorem extend : ParityCayley.Data (h.closed e u) (Wick.parity e c u) :=
  ⟨closure_dense _ _ _ _ _,closure_formal _ _ _ _ _ (h.symmetry e),
    Wick.invol e c u,closure_odd _ _ _ _ _ (h.symmetry e)⟩

def generator := (h.extend e u).op

theorem sa : IsSelfAdjoint (h.generator e u) := (h.extend e u).selfAdjoint

theorem extends_bare : h.bare e u ≤ h.generator e u := by
  apply le_trans _ (h.extend e u).extends_operator
  apply LinearPMap.le_of_le_graph
  rw [closed,closure_graph _ _ _ _ _ (h.symmetry e)]
  exact Submodule.le_topologicalClosure _

def step := Wick.action e c u (matrix e s t c f) (h.matrix_rapid h.ne e)

theorem powers (x : fast e c u) (n : ℕ) :
    (((h.step e u ^ n) x).val,((h.step e u ^ (n+1)) x).val) ∈ (h.generator e u).graph :=
  LinearPMap.le_graph_of_le (h.extend e u).extends_operator
    (Wick.powers_graph _ _ _ _ (h.matrix_rapid h.ne e) (h.symmetry e) x n)

theorem strong (x : core e c u) :
    ∃ y : fixed e, (x.val,y) ∈ (h.generator e u).graph ∧
      Tendsto (fun K : Finset Site => ∫ r in s..t,
        Window.raise c f r • interaction e c u r K x) atTop (𝓝 y) :=
  ⟨h.bare e u x,LinearPMap.le_graph_of_le (h.extends_bare e u)
    ((h.bare e u).mem_graph x),
    Wick.switched e c u s t (Window.raise c f) (h.raise c).regular.continuous
      (h.decay_matrix h.ne e) x⟩

#print axioms sa
#print axioms powers
#print axioms strong

end Drive

end Window

end ADM.Quantum.HJ.TensorCubic
