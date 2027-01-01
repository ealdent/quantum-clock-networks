import DeSitterWickRead

/-! # Three real positions, with all intermediate graph domains -/
noncomputable section
namespace ADM.Quantum.HJ.Flow.DeSitter.Torus
open ADM.Gowdy
open Real Filter TorusSpace
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
open Operator.Spectrum
open Operator.Spectrum.Occupation (Pattern vector word)

namespace Wick
open EinsteinVertex.Collinear (cutoff mem_cutoff cutoff_tendsto)
open HJ.TensorCubic (V)


open Triad (Side)
variable (e : Catalog) (c t : ℝ)

def propagate (i : ℕ) (b : Side) (f : Pattern → Space) (w : Pattern) :=
  ∑ up : Bool, ∑ q : Bool, singleFactor b (Triad.amp c (k e i) t) q up (w i) •
    f (jump i q up w)

theorem propagate_graph (i : ℕ) (b : Side) {f f' : Pattern → Space}
    {P : Submodule ℂ (Space × Space)} (h : ∀ w, (f w,f' w) ∈ P) (w : Pattern) :
    (propagate e c t i b f w,propagate e c t i b f' w) ∈ P := by
  let a := fun q up => singleFactor b (Triad.amp c (k e i) t) q up (w i)
  have H := P.sum_mem (t := Finset.univ) (fun up _ => P.sum_mem (t := Finset.univ)
    (fun q _ => P.smul_mem (a q up) (h (jump i q up w))))
  convert H using 1

def baseKet (w : Pattern) := prepare e c t (vector w)

theorem propagate_first (i : ℕ) (b : Side) (w : Pattern) :
    (baseKet e c t w,propagate e c t i b (baseKet e c t) w) ∈
      (Triad.position e c t i b).graph := by
  rw [propagate,Finset.sum_comm]
  exact read_graph e c t i b w

variable (g : Triad)

def triple (a b d : Side) : Pattern → Space :=
  propagate e c t (g.i e) a (propagate e c t (g.j e) b
    (propagate e c t (g.l e) d (baseKet e c t)))

/-- The input and output are in the ambient Hilbert space. For a
balanced input, the Einstein combination returns to the physical space. -/
def chain (a b d : Side) (x y : Space) : Prop :=
  ∃ v w : Space,
    (x,v) ∈ (Triad.position e c t (g.i e) a).graph ∧
    (v,w) ∈ (Triad.position e c t (g.j e) b).graph ∧
    (w,y) ∈ (Triad.position e c t (g.l e) d).graph

theorem triple_graph (a b d : Side) (w : Pattern) :
    chain e c t g a b d (baseKet e c t w) (triple e c t g a b d w) := by
  refine ⟨_,_,propagate_first e c t (g.i e) a w,
    propagate_graph e c t (g.i e) a (propagate_first e c t (g.j e) b) w,?_⟩
  exact propagate_graph e c t (g.i e) a
    (propagate_graph e c t (g.j e) b (propagate_first e c t (g.l e) d)) w

#print axioms propagate_graph
#print axioms triple_graph
end Wick
end ADM.Quantum.HJ.Flow.DeSitter.Torus
