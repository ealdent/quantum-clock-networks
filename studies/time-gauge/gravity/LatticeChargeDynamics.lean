import LatticeChargeBase
import DeSitterFlowDynamics

/-! # The obstruction is invariant under oscillator evolution

A real linear canonical change may vary between sites. The only matching
needed is that the sine and cosine of the same wave and polarization
use the same change. -/
noncomputable section
namespace ADM.Quantum.LatticeCharge
open TorusSpace Wheeler Filter
open TensorForm (Index Ray vector)
open LatticeTT (mode pol)
open HJ (rescale background movedMomentum movedTangent)
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1500000
open ADM.Gowdy.UV (Step)
open HJ.Flow.DeSitter (Mode)

def topData (M : Site → Step) (x p : Data) : Data :=
  fun i => (M (i.1,i.2.1)).top (x i) (p i)

def botData (M : Site → Step) (x p : Data) : Data :=
  fun i => (M (i.1,i.2.1)).bot (x i) (p i)

theorem angular_change (M : Site → Step) (i : Site) (x p : Data) :
    angular i (topData M x p) (botData M x p) = (M i).det * angular i x p := by
  rcases i with ⟨q,a⟩
  simp only [angular,topData,botData,idx,Step.top,Step.bot,Step.det]
  ring

theorem canonical (M : Site → Step) (S : Finset Site) (h : ∀ i ∈ S, (M i).det = 1)
    (x p : Data) : charge S (topData M x p) (botData M x p) = charge S x p := by
  funext j
  apply Finset.sum_congr rfl
  intro i hi
  rw [angular_change,h i hi,one_mul]

abbrev Solutions (c : ℝ) := (i : Index) → Mode c (TensorForm.K i)

variable {c : ℝ}

def coordinates (F : Solutions c) (t : ℝ) : Data := fun i => (F i).x t
def momenta (F : Solutions c) (t : ℝ) : Data := fun i => (F i).p t
def scaledCoord (F : Solutions c) (t : ℝ) : Data := fun i => (F i).y t
def scaledMomentum (F : Solutions c) (d t : ℝ) : Data := fun i => (F i).momentum d t

theorem conserved (F : Solutions c) (S : Finset Site) (s t : ℝ) :
    charge S (coordinates F t) (momenta F t) = charge S (coordinates F s) (momenta F s) := by
  funext j
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (fun u : ℝ => (i.1.val j : ℝ)*u)
  simp only [angular,coordinates,momenta]
  rw [mul_comm ((F (idx i 1)).x t),mul_comm ((F (idx i 1)).x s)]
  exact (F (idx i 0)).wronskian (F (idx i 1)) s t

theorem comoving (F : Solutions c) (S : Finset Site) (d t : ℝ) :
    charge S (scaledCoord F t) (scaledMomentum F d t) =
      charge S (coordinates F t) (momenta F t) := by
  funext j
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (fun u : ℝ => (i.1.val j : ℝ)*u)
  simp only [angular,scaledCoord,scaledMomentum,coordinates,momenta]
  rw [mul_comm ((F (idx i 1)).y t),mul_comm ((F (idx i 1)).x t)]
  exact (F (idx i 0)).canonical (F (idx i 1)) d t

theorem scaled_conserved (F : Solutions c) (S : Finset Site) (d e s t : ℝ) :
    charge S (scaledCoord F t) (scaledMomentum F d t) =
      charge S (scaledCoord F s) (scaledMomentum F e s) := by
  rw [comoving,comoving,conserved F S s t]

#print axioms canonical
#print axioms conserved
#print axioms comoving
#print axioms scaled_conserved
end ADM.Quantum.LatticeCharge
