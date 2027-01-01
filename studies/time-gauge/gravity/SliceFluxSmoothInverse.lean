import SliceFluxSmooth
import SliceFluxDeformJoint

/-! # The graph inverse and all its spatial derivatives vary smoothly -/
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
open Classical in
def marginAt (V : R) := if h : Spacelike V then margin h else 0

theorem marginAt_eq (h : Spacelike T) : marginAt T = margin h := dif_pos h

theorem regular_mag (T N : R) : Regular (fun s => mag (normal (T+s • N))) := by
  simp only [mag,normal,sq]
  apply Regular.sum
  intro j
  have hd := (Regular.line T N).spatial j
  exact hd.mul hd

theorem regular_margin (h : Spacelike T) (N : R) :
    Regular (fun s => marginAt (T+s • N)) := by
  intro x
  have hn := (Regular.fixed 1).sub (regular_mag T N)
  have hz : eval x (1 - mag (normal (T+(0:ℝ) • N))) ≠ 0 := by
    rw [_root_.zero_smul,add_zero,map_sub,map_one]
    exact (sub_pos.mpr (h x)).ne'
  apply ((hn x).inv hz).congr_of_eventuallyEq
  have ht : Tendsto Prod.fst (𝓝 ((0:ℝ),x)) (𝓝 0) := continuousAt_fst
  filter_upwards [ht.eventually (h.line N)] with y hy
  rw [marginAt_eq hy]
  rfl

variable {F G : ℝ → Data}

theorem Smooth.congr (hf : Smooth F) (e : F =ᶠ[𝓝 0] G) : Smooth G :=
  ⟨fun j k => (hf.1 j k).congr (e.mono fun _ he => by dsimp only; rw [he]),
    fun j k => (hf.2 j k).congr (e.mono fun _ he => by dsimp only; rw [he])⟩

theorem Smooth.inverse (hf : Smooth F) (h : Spacelike T) (N : R) :
    Smooth (fun s => inverseAt (T+s • N) (F s)) := by
  let v := fun s : ℝ => normal (T+s • N)
  have hv : ∀ j, Regular (fun s => v s j) := fun j => (Regular.line T N).spatial j
  have hp := hf.pencil_op v hv
  refine (hf.add ((hp.add (hp.pencil_op v hv)).smul (regular_margin h N))).congr ?_
  filter_upwards [h.line N] with s hs
  rw [inverseAt_eq hs,marginAt_eq hs]
  rfl

#print axioms marginAt_eq
#print axioms regular_mag
#print axioms regular_margin
#print axioms Smooth.congr
#print axioms Smooth.inverse

end ADM.Slice.GraphFlux
