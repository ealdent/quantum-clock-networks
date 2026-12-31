import SliceFluxSpacetime
import PeriodicJetSpatial

/-! # Joint smoothness and continuity of the periodic mean -/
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
/-- Joint regularity of the one-parameter family at the starting graph. -/
def Regular (f : ℝ → R) : Prop :=
  ∀ x : Point, ContDiffAt ℝ ∞ (fun y : Joint => eval y.2 (f y.1)) (0,x)

def Smooth (F : ℝ → Data) : Prop :=
  (∀ j k, Regular fun s => (F s).1 j k) ∧ (∀ j k, Regular fun s => (F s).2 j k)

variable {f g : ℝ → R}

theorem Regular.fixed (c : R) : Regular (fun _ => c) := fun _ =>
  ((smooth c).comp contDiff_snd).contDiffAt

theorem Regular.line (T N : R) : Regular (fun s => T+s • N) := by
  intro x
  simp only [map_add,map_smul,smul_eq_mul]
  exact (Regular.fixed T x).add (contDiffAt_fst.mul (Regular.fixed N x))

theorem Regular.congr (hf : Regular f) (he : f =ᶠ[𝓝 0] g) : Regular g := by
  intro x
  apply (hf x).congr_of_eventuallyEq
  have ht : Tendsto Prod.fst (𝓝 ((0:ℝ),x)) (𝓝 0) := continuousAt_fst
  exact (ht.eventually he).mono
    fun _ hu => congrArg (eval _) hu.symm

theorem Regular.add (hf : Regular f) (hg : Regular g) : Regular (fun s => f s + g s) := by
  intro x
  simp only [map_add]
  exact (hf x).add (hg x)

theorem Regular.neg (hf : Regular f) : Regular (fun s => -f s) := by
  intro x
  simp only [map_neg]
  exact (hf x).neg

theorem Regular.sub (hf : Regular f) (hg : Regular g) : Regular (fun s => f s - g s) := by
  intro x
  simp only [map_sub]
  exact (hf x).sub (hg x)

theorem Regular.mul (hf : Regular f) (hg : Regular g) : Regular (fun s => f s * g s) := by
  intro x
  simp only [map_mul]
  exact (hf x).mul (hg x)

theorem Regular.sum (v : ℝ → I → R) (hv : ∀ j, Regular (fun s => v s j)) :
    Regular fun s => ∑ j, v s j := by
  simp only [Fin.sum_univ_three]
  exact ((hv 0).add (hv 1)).add (hv 2)

theorem Regular.spatial (hf : Regular f) (i : I) : Regular (fun s => chart.d i (f s)) :=
  fun x => contDiffAt_eval_d (F:=f) (hf x) i

theorem Regular.mean (hf : Regular f) : ContinuousAt (fun s => avg (f s)) 0 := by
  obtain ⟨u,hu⟩ := exists_variation_of_contDiffAt f hf
  exact hu.average.continuousAt

#print axioms Regular.fixed
#print axioms Regular.line
#print axioms Regular.congr
#print axioms Regular.add
#print axioms Regular.neg
#print axioms Regular.sub
#print axioms Regular.mul
#print axioms Regular.sum
#print axioms Regular.spatial
#print axioms Regular.mean

end ADM.Slice.GraphFlux
