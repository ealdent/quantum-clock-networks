import SliceFluxCreatorDeriv
import SliceFluxAction

/-! # Strong differentiation on every finite-particle vector with no frequency ceiling -/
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
open Tidal.Fock (Core)

variable {F G : ℝ → Data}

def change (T N : R) (F G : ℝ → Data) (s : ℝ) :=
  G s - rate (T+s • N) N (F s)

theorem smooth_change (h : Spacelike T) (N : R) (hf : Smooth F) (hg : Smooth G) :
    Smooth (change T N F G) := by
  unfold change
  simp only [sub_eq_add_neg]
  exact hg.add (((hf.advance_op h N).smul (Regular.fixed N)).neg)

theorem action_deriv (h : Spacelike T) (N : R) (hf : Smooth F) (hg : Smooth G)
    (hv : ∀ᶠ s : ℝ in 𝓝 0, Velocity (fun t => F (s+t)) (G s)) (x : Core) :
    HasDerivAt (fun s : ℝ => action (T+s • N) (F s) x)
      (action T (G 0 - rate T N (F 0)) x) 0 := by
  let g := fun (m : Label) (s : ℝ) => quantumTerm (creator (T+s • N) (F s)) m x
  let d := fun (m : Label) (s : ℝ) => quantumTerm
    (creator (T+s • N) (change T N F G s)) m x
  obtain ⟨u,hu,hm⟩ := amplitude_majorant (smooth_change h N hf hg) h N
  obtain ⟨B,hb,hn⟩ := quantumTerm_bound x
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp ((h.line N).and (hv.and hm))
  have ha (m : Label) (s : ℝ) (hy : s ∈ Metric.ball 0 r) :
      HasDerivAt (g m) (d m s) s := by
    obtain ⟨hk,hv',_⟩ := hs hy
    exact quantumTerm_deriv (a:=fun t => creator (T+t • N) (F t))
      (b:=creator (T+s • N) (change T N F G s)) m x (creator_deriv hk hv' m)
  have hd (m : Label) (s : ℝ) (hy : s ∈ Metric.ball 0 r) : ‖d m s‖ ≤ B * u m := by
    obtain ⟨_,_,he⟩ := hs hy
    exact (hn _ m).trans (mul_le_mul_of_nonneg_left (he m) hb)
  have hz : Summable (fun m => g m 0) := by
    simp only [g,_root_.zero_smul,add_zero]
    exact (quantumSum h _ x).summable
  have he := hasDerivAt_tsum_of_isPreconnected (hu.mul_left B) Metric.isOpen_ball
    (convex_ball (0:ℝ) r).isPreconnected ha hd (Metric.mem_ball_self hr) hz
    (Metric.mem_ball_self hr)
  simpa only [g,d,action,change,_root_.zero_smul,add_zero] using he

#print axioms smooth_change
#print axioms action_deriv

end ADM.Slice.GraphFlux
