import GowdyVolumeUVRowDomain
import GowdyHistoryTestUnique

/-! # A closed signed Hamiltonian specified directly by the rows, with weak uniqueness -/
noncomputable section
namespace ADM.Gowdy.VolumeUV
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Product (Op Vacuum Space cutoff)
open VolumeUVProduct (Admissible implement implement_tendsto)
open Weyl (phase phase_add phase_norm phase_zero phase_cont)
open scoped InnerProductSpace ComplexConjugate
open History (Kin Dynamics)
open MeasureTheory VolumeUVDirect
open VolumeUVCdf (cdf)
open ArealFourier (fourier tensor tensor_norm tensor_ae)

open Set
variable {k a A s : ℝ} {r : ℝ → ℝ}
open Product (Word slot reference)
variable {f : Word ground} {b L U : ℝ}

variable {y : Radiation}

/-- Constructed by graph closure on finite words and direct integration.
The evolution does not enter the definition. -/
def rowHamiltonian (s b : ℝ) : LinearPMap ℂ State State :=
  (instantaneous s b).toLinearPMap

theorem rowHamiltonian_graph (s b : ℝ) :
    (rowHamiltonian s b).graph = instantaneous s b :=
  VolumeUVGraph.symmetric_eq _ (instantaneous_dense s b) (instantaneous_symmetric s b)

theorem rowHamiltonian_dense (s b : ℝ) :
    Dense ((rowHamiltonian s b).domain : Set State) := by
  refine (instantaneous_dense s b).mono ?_
  intro x hx
  rw [SetLike.mem_coe,LinearPMap.mem_domain_iff,rowHamiltonian_graph]
  exact hx

theorem rowHamiltonian_closed (s b : ℝ) : (rowHamiltonian s b).IsClosed := by
  change IsClosed ((rowHamiltonian s b).graph : Set (State × State))
  rw [rowHamiltonian_graph]
  exact instantaneous_closed s b

theorem rowHamiltonian_symm (s b : ℝ) :
    (rowHamiltonian s b).IsFormalAdjoint (rowHamiltonian s b) := by
  intro x y
  have h := (rowHamiltonian s b).mem_graph x
  have j := (rowHamiltonian s b).mem_graph y
  rw [rowHamiltonian_graph] at h j
  exact instantaneous_symmetric s b _ _ _ _ h j

theorem row_equation {x : State} (hx : x ∈ rowData s a) (b : ℝ) :
    ∃ hm : orbit s a x b ∈ (rowHamiltonian s b).domain,
      HasDerivAt (orbit s a x) ((-Complex.I) • rowHamiltonian s b ⟨orbit s a x b,hm⟩) b := by
  have hg := (mem_rowData.mp hx).2 b
  rw [← rowHamiltonian_graph] at hg
  obtain ⟨z,hz,he⟩ := (rowHamiltonian s b).mem_graph_iff.mp hg
  change z.val = orbit s a x b at hz
  have hm := hz ▸ z.property
  refine ⟨hm,?_⟩
  rw [show (⟨orbit s a x b,hm⟩ : (rowHamiltonian s b).domain) = z from Subtype.ext hz.symm,he]
  dsimp only
  rw [smul_smul,neg_mul,Complex.I_mul_I,neg_neg,one_smul]
  exact ((mem_rowData.mp hx).1 b).hasDerivAt

theorem row_weak_iff (s a : ℝ) (y : ℝ → State) :
    Dynamics.ByParts (instantaneous s) y ↔ ∀ b, y b = orbit s a (y a) b :=
  (regularHistory s).byParts_iff (G := instantaneous s)
    (instantaneous_symmetric s) (rowData_dense s) a y

theorem row_unique {Y : ℝ → State} (hY : Y ∈ Dynamics.strongPaths (instantaneous s))
    (a b : ℝ) : Y b = orbit s a (Y a) b :=
  (row_weak_iff s a Y).mp (Dynamics.strong_byParts (G := instantaneous s)
    (instantaneous_symmetric s) hY) b

#print axioms rowHamiltonian
#print axioms rowHamiltonian_graph
#print axioms rowHamiltonian_dense
#print axioms rowHamiltonian_closed
#print axioms rowHamiltonian_symm
#print axioms row_equation
#print axioms row_weak_iff
#print axioms row_unique

end ADM.Gowdy.VolumeUV
