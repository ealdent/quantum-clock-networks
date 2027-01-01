import SplitWickLimit
import SplitLimit
import SplitLocal

/-! # The centered Fourier cube and the periodic lattice are the same regulator -/
noncomputable section
namespace ADM.Split
open SplitLimit SplitWick Finset
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Filter TorusSpace
namespace W

open SplitWick.Wave.Cube (Frequency Phase SmoothPeriodic sampled side scale frame)

variable {κ : Type} {n : ℕ}

def index (j : ℕ) := 2*(j+10)
theorem side_eq (j : ℕ) : side j = index j + 1 := rfl
theorem index_ge (j : ℕ) : 20 ≤ index j := by unfold index; omega
theorem index_top : Tendsto index atTop atTop :=
  tendsto_atTop_mono (fun j => by change j ≤ 2*(j+10); omega) tendsto_id

theorem periodic_wave (q : Phase κ) (h : SmoothPeriodic q) (z : κ × Bool) (i : Axis) :
    Function.Periodic (q z) ((2*Real.pi) • TorusSpace.axis i) := by
  intro x
  let r : Frequency := fun j => if i = j then 1 else 0
  have he : x + (2*Real.pi) • TorusSpace.axis i = Wave.Cube.shift x r := by
    funext j
    by_cases ht : i = j <;> simp [r,Wave.Cube.shift,TorusSpace.axis,ht]
  rw [he,(h z).2]

def periodicData (q : Phase κ) (h : SmoothPeriodic q) (z : κ × Bool) : R :=
  ⟨q z,(h z).1,periodic_wave q h z⟩

theorem point_eq (x : Site n) : node n x = Wave.Cube.point (n:=n+1) x := by
  funext i
  simp [node,offset,mesh,lift,Wave.Cube.point,Wave.Cube.angle]
  ring

theorem sample_eq (n : ℕ) (q : Phase κ) (h : SmoothPeriodic q) :
    sampled (n+1) q = restrict n (periodicData q h) := by
  funext a
  change q a.2 (Wave.Cube.point a.1) = q a.2 (node n a.1)
  rw [point_eq]

def external (L : (κ × Bool → R) → ℝ) : Wave.ClassicalData Frequency κ :=
  fun T q => (L (periodicData (Wave.Cube.synthesize T q) (Wave.Cube.synthesize_smooth T q)) : ℂ)

def full (L : (κ × Bool → R) → ℝ) (q : Phase κ) : ℂ := by
  classical
  exact if h : SmoothPeriodic q then L (periodicData q h) else 0

theorem full_data (L : (κ × Bool → R) → ℝ) : Wave.Cube.data (full L) = external L := by
  funext T q
  simp only [Wave.Cube.data,full,external,dif_pos (Wave.Cube.synthesize_smooth T q)]

def sym (P : Chart n κ) (x : Config n κ) :=
  Wave.value P.terms (fun i => (P.c i : ℂ)) P.w x

theorem sym_eq (P : Chart n κ) (x : Config n κ) : sym P x = (P.eval x:ℂ) := by
  simp [sym,Wave.value,Block.eval,mono]

variable [DecidableEq κ]
def system (n : ℕ) (κ : Type) [DecidableEq κ] : Family (Addr n κ) (Grid.Op Frequency κ) :=
  (frame (n+1)).family κ

theorem scaling (n : ℕ) : 2 * (Wave.Cube.siteScale (n+1))^2 = count n := by
  rw [Wave.Cube.siteScale_sq,count]
  ring

theorem quantum_law (n : ℕ) (κ : Type) [DecidableEq κ] : CCR (symp n) (system n κ) :=
  from_C rfl (scaling n)
end W

#print axioms W.side_eq
#print axioms W.index_ge
#print axioms W.index_top
#print axioms W.periodic_wave
#print axioms W.point_eq
#print axioms W.sample_eq
#print axioms W.full_data
#print axioms W.sym_eq
#print axioms W.scaling
#print axioms W.quantum_law

end ADM.Split
