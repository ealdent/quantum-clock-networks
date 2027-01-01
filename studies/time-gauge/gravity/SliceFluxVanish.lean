import SliceFluxRowInverse

/-! # Higher energy estimates on errors whose first spatial jets vanish -/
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
variable {F : ℝ → Data} {G : Data} {U : ℝ → R} {M : R}

theorem Rows.advance_op (hf : Rows F G) (hu : JetVariation U M) (h : Spacelike (U 0)) :
    Rows (fun s => advance (U s) (F s))
      (invRate (U 0) M (-curlOp (F 0)) (-curlOp G)) :=
  hf.curl.neg.inverse hu h

theorem curl_zero : curlOp 0 = 0 := by simpa only [sub_self] using curl_sub 0 0

theorem solve_zero (h : Spacelike T) : solve h 0 = 0 := by
  apply gate_injective h
  rw [gate_solve,map_zero]

structure Vanishes (F : ℝ → Data) : Prop where
  at_zero : F 0 = 0
  rows : Rows F 0

theorem Vanishes.inverse (hf : Vanishes F) (hu : JetVariation U M) (h : Spacelike (U 0)) :
    Vanishes (fun s => inverseAt (U s) (F s)) := by
  constructor
  · rw [hf.at_zero,inverseAt_eq h,solve_zero]
  simpa only [invRate,hf.at_zero,inverseAt_eq h,solve_zero,map_zero,add_zero] using
    hf.rows.inverse hu h

theorem Vanishes.curl (hf : Vanishes F) : Vanishes (fun s => curlOp (F s)) :=
  ⟨by rw [hf.at_zero,curl_zero],by simpa only [curl_zero] using hf.rows.curl⟩

theorem Vanishes.neg (hf : Vanishes F) : Vanishes (fun s => -F s) :=
  ⟨by rw [hf.at_zero,neg_zero],by simpa only [neg_zero] using hf.rows.neg⟩

theorem Vanishes.gated (hf : Vanishes F) (hu : JetVariation U M) :
    Vanishes (fun s => gate (U s) (F s)) :=
  ⟨by rw [hf.at_zero,map_zero],by simpa only [hf.at_zero,map_zero,sub_zero] using hf.rows.gated hu⟩

def twiceAdvance (T : R) (F : Data) := advance T (advance T F)

theorem Vanishes.advance_n (hf : Vanishes F) (hu : JetVariation U M)
    (h : Spacelike (U 0)) (n : ℕ) :
    Vanishes (fun s => (twiceAdvance (U s))^[n] (F s)) := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    exact ((ih.curl.neg.inverse hu h).curl.neg.inverse hu h)
#print axioms Rows.advance_op
#print axioms curl_zero
#print axioms solve_zero
#print axioms Vanishes.inverse
#print axioms Vanishes.curl
#print axioms Vanishes.neg
#print axioms Vanishes.gated
#print axioms Vanishes.advance_n

end ADM.Slice.GraphFlux
