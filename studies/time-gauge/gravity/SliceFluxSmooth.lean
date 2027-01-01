import SliceFluxFamily

/-! # Joint regularity of tensor families under spatial operations -/
noncomputable section
namespace ADM.Slice.GraphFlux
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open TorusSpace
open Quantum
open Quantum.LatticeTT (Lattice turn freq pol pol_pair pol_tt turn_skew turn_twice
  freq_pos freq_sq orthogonalPartner)
open scoped Real
set_option maxRecDepth 3500
variable {p q : Lattice} {T : R} {w r : ℝ}
variable {F G : ℝ → Data} {c : ℝ → R}

theorem Smooth.fixed (A : Data) : Smooth (fun _ => A) :=
  ⟨fun _ _ => Regular.fixed _,fun _ _ => Regular.fixed _⟩

theorem Smooth.add (h : Smooth F) (k : Smooth G) : Smooth (fun s => F s + G s) :=
  ⟨fun i j => (h.1 i j).add (k.1 i j),fun i j => (h.2 i j).add (k.2 i j)⟩

theorem Smooth.neg (h : Smooth F) : Smooth (fun s => -F s) :=
  ⟨fun i j => (h.1 i j).neg,fun i j => (h.2 i j).neg⟩

theorem Smooth.smul (h : Smooth F) (hc : Regular c) : Smooth (fun s => c s • F s) :=
  ⟨fun i j => hc.mul (h.1 i j),fun i j => hc.mul (h.2 i j)⟩

theorem Smooth.sum (V : ℝ → I → Data) (h : ∀ i, Smooth (fun s => V s i)) :
    Smooth fun s => ∑ i, V s i := by
  simp only [Fin.sum_univ_three]
  exact ((h 0).add (h 1)).add (h 2)

theorem Smooth.grad_op (h : Smooth F) (i : I) : Smooth (fun s => grad i (F s)) :=
  ⟨fun j k => (h.1 j k).spatial i,fun j k => (h.2 j k).spatial i⟩

theorem Smooth.pencil_op (h : Smooth F) (v : ℝ → Vec R)
    (hv : ∀ j, Regular (fun s => v s j)) :
    Smooth (fun s => pencil (v s) (F s)) := by
  have he (A : ℝ → Tensor R) (ha : ∀ j k, Regular (fun s => A s j k)) (j k : I) :
      Regular (fun s => cross (v s) (A s) j k) := by
    fin_cases j
    · exact ((hv 1).mul (ha 2 k)).sub ((hv 2).mul (ha 1 k))
    · exact ((hv 2).mul (ha 0 k)).sub ((hv 0).mul (ha 2 k))
    · exact ((hv 0).mul (ha 1 k)).sub ((hv 1).mul (ha 0 k))
  exact ⟨fun i j => (he (fun s => (F s).2) h.2 i j).neg,he (fun s => (F s).1) h.1⟩

theorem Smooth.curl (h : Smooth F) : Smooth (fun s => curlOp (F s)) :=
  Smooth.sum (fun s i => grad i (K i (F s))) fun i =>
    (h.pencil_op (fun _ => axisR i) (fun _ => Regular.fixed _)).grad_op i

#print axioms Smooth.fixed
#print axioms Smooth.add
#print axioms Smooth.neg
#print axioms Smooth.smul
#print axioms Smooth.sum
#print axioms Smooth.grad_op
#print axioms Smooth.pencil_op
#print axioms Smooth.curl

end ADM.Slice.GraphFlux
