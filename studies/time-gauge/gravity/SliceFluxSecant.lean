import SliceFluxExpansion

/-! # A smooth secant through the moving graph inverse -/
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

theorem Expansion.smul_line (hf : Expansion F G) (N M : R) :
    Expansion (fun s : ℝ => (N+s • M) • F s) (M • F 0 + N • G) := by
  obtain ⟨B,hb,h0,he⟩ := hf
  refine ⟨fun s => M • F 0 + (N+s • M) • B s,
    (Smooth.fixed _).add (hb.smul (Regular.line N M)),?_,?_⟩
  · simp [h0]
  filter_upwards [he] with s hs
  rw [_root_.zero_smul,add_zero,hs,smul_add,smul_add,add_smul,smul_assoc,smul_comm (N+s • M)]
  abel

def invRate (T N : R) (F G : Data) : Data :=
  inverseAt T (G + pencil (normal N) (inverseAt T F))

theorem Expansion.inverse (hf : Expansion F G) (h : Spacelike T) (N : R) :
    Expansion (fun s => inverseAt (T+s • N) (F s)) (invRate T N (F 0) G) := by
  obtain ⟨B,hb,h0,he⟩ := hf
  let P := pencil (normal N) (inverseAt T (F 0))
  refine ⟨fun s => inverseAt (T+s • N) (B s + P),
    (hb.add (Smooth.fixed _)).inverse h N,?_,?_⟩
  · simp [h0,invRate,P]
  filter_upwards [he,h.line N] with s hs hk
  have hm (v : Data) : gate (T+s • N) (s • v) = s • gate (T+s • N) v :=
    ((gate (T+s • N)).restrictScalars ℝ).map_smul s v
  apply gate_injective hk
  simp only [P,_root_.zero_smul,add_zero,inverseAt_eq h,inverseAt_eq hk]
  rw [map_add,hm,gate_solve,gate_solve,gate_line,gate_solve,hs,smul_add]
  abel
#print axioms Expansion.smul_line
#print axioms Expansion.inverse

end ADM.Slice.GraphFlux
