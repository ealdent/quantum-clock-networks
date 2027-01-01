import SliceFluxSecant

/-! # Moving density tests and their spatial curls -/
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
variable {F G U V : ℝ → Data}

/-- A family with smoothly varying strong difference quotients along a line. -/
structure Tangent (F G : ℝ → Data) : Prop where
  raw : Smooth F
  prime : Smooth G
  slope : ∀ᶠ s : ℝ in 𝓝 0, Expansion (fun t => F (s+t)) (G s)

theorem Tangent.line (A D : Data) :
    Tangent (fun s : ℝ => A+s • D) (fun _ => D) := by
  refine ⟨Smooth.affine _ _,Smooth.fixed _,Eventually.of_forall ?_⟩
  intro s
  simp only [add_smul,← add_assoc]
  exact Expansion.line _ _

theorem Tangent.add (hf : Tangent F G) (hu : Tangent U V) :
    Tangent (fun s => F s + U s) (fun s => G s + V s) := by
  refine ⟨hf.raw.add hu.raw,hf.prime.add hu.prime,?_⟩
  filter_upwards [hf.slope,hu.slope] with s hs hk
  exact hs.add hk

theorem Tangent.curl (hf : Tangent F G) :
    Tangent (fun s => curlOp (F s)) (fun s => curlOp (G s)) := by
  refine ⟨hf.raw.curl,hf.prime.curl,?_⟩
  filter_upwards [hf.slope] with s hs
  exact hs.curl

theorem Tangent.smul_line (hf : Tangent F G) (N M : R) :
    Tangent (fun s : ℝ => (N+s • M) • F s)
      (fun s => M • F s + (N+s • M) • G s) := by
  refine ⟨hf.raw.smul (Regular.line _ _),
    (hf.raw.smul (Regular.fixed M)).add (hf.prime.smul (Regular.line N M)),?_⟩
  filter_upwards [hf.slope] with s hs
  simpa only [add_zero,add_smul,← add_assoc] using hs.smul_line (N+s • M) M

theorem Tangent.inverse (hf : Tangent F G) (h : Spacelike T) (N : R) :
    Tangent (fun s => inverseAt (T+s • N) (F s))
      (fun s => invRate (T+s • N) N (F s) (G s)) := by
  have hi := hf.raw.inverse h N
  refine ⟨hi,(hf.prime.add
    (hi.pencil_op (fun _ => normal N) (fun _ => Regular.fixed _))).inverse h N,?_⟩
  filter_upwards [hf.slope,h.line N] with s hs hk
  simpa only [add_zero,add_smul,← add_assoc] using hs.inverse hk N
#print axioms Tangent.line
#print axioms Tangent.add
#print axioms Tangent.curl
#print axioms Tangent.smul_line
#print axioms Tangent.inverse

end ADM.Slice.GraphFlux
