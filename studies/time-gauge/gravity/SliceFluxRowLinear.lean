import SliceFluxRows

/-! # Spatial derivatives and bundle maps on detector variations -/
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
variable {F : ℝ → Data} {G : Data}

theorem Rows.sum {ι : Type} (s : Finset ι) (f : ℝ → ι → Data) (g : ι → Data)
    (h : ∀ i ∈ s, Rows (fun t => f t i) (g i)) :
    Rows (fun t => ∑ i ∈ s, f t i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty,smul_zero,add_zero] using Rows.line 0 0
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem Rows.constant (A : Data) : Rows (fun _ => A) 0 := by
  simpa only [smul_zero,add_zero] using Rows.line A 0

theorem Rows.linear (hf : Rows F G) (L : Module.End R Data) :
    Rows (fun s => L (F s)) (L G) := by
  have h := Rows.sum Finset.univ
    (fun s i => slot (F s) (address i) • L (single 1 (address i)))
    (fun i => slot G (address i) • L (single 1 (address i)))
    (fun i _ => by
      simpa only [smul_zero,add_zero] using
        (Rows.constant (L (single 1 (address i)))).smul (hf (address i)))
  simpa only [← map_smul,← map_sum,slot_expand] using h

theorem Rows.spatial (hf : Rows F G) (i : I) :
    Rows (fun s => grad i (F s)) (grad i G) := by
  rw [rows_iff]
  exact ⟨fun j k => (hf (.E j k)).d i,fun j k => (hf (.B j k)).d i⟩

theorem Rows.curl (hf : Rows F G) :
    Rows (fun s => curlOp (F s)) (curlOp G) :=
  Rows.sum Finset.univ (fun s i => grad i (K i (F s))) (fun i => grad i (K i G))
    (fun i _ => (hf.linear (K i)).spatial i)
#print axioms Rows.sum
#print axioms Rows.constant
#print axioms Rows.linear
#print axioms Rows.spatial
#print axioms Rows.curl

end ADM.Slice.GraphFlux
