import BargmannMatrix
import LatticeChartLinearFlow

/-! # Circular canonical coordinates and the exact nonlinear coherent kernel -/
noncomputable section
namespace ADM.Quantum.ScaleTT
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site)
open LatticeChart Bargmann
open scoped Topology ContDiff ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 970000

variable {S T : Finset Site} {s c r : ℝ}

abbrev Mode (S : Finset Site) := ↥S × Bool
abbrev Occ (S : Finset Site) := Multiset (Mode S)

structure Frame where
  width : Site → ℝ
  pos : ∀ i, 0 < width i
  unit : ℝ
  positive : 0 < unit

variable (b : Frame)

def Frame.hbar := b.unit^2

theorem Frame.hbar_pos : 0 < b.hbar := pow_pos b.positive _

def Frame.q (z : Mode S → ℂ) : Coord S := fun i j =>
  b.unit / b.width i.val * (if j = 0 then (z (i,true) + z (i,false)).re
    else (z (i,true) - z (i,false)).im)

def Frame.p (z : Mode S → ℂ) : Coord S := fun i j =>
  b.unit * b.width i.val * (if j = 0 then (z (i,true) + z (i,false)).im
    else -(z (i,true) - z (i,false)).re)

def Frame.decode (S : Finset Site) : Phase (Mode S) →L[ℝ] Input S :=
  LinearMap.toContinuousLinearMap {
    toFun := fun z => (z.1,b.q z.2,b.p z.2)
    map_add' := by
      intro z w
      refine Prod.ext rfl (Prod.ext ?_ ?_) <;> funext i j <;>
        simp only [q,p,Prod.fst_add,Prod.snd_add,Pi.add_apply,Complex.add_re,Complex.add_im,
          Complex.sub_re,Complex.sub_im] <;> split <;> ring
    map_smul' := by
      intro a z
      refine Prod.ext rfl (Prod.ext ?_ ?_) <;> funext i j <;>
        simp only [q,p,RingHom.id_apply,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,Complex.add_re,Complex.add_im,
          Complex.sub_re,Complex.sub_im,Complex.smul_re,Complex.smul_im,
          smul_eq_mul] <;> split <;> ring }

@[simp] theorem Frame.decode_origin (r : ℝ) :
    b.decode S (origin r) = (r,0,0) := by
  change (r,b.q 0,b.p 0) = _
  simp [q,p,funext_iff]

def radial (z : Phase (Mode S)) : ℝ := ∑ i, Complex.normSq (z.2 i)

def kernel (u : LatticeChart.Chart S s c) (z : Phase (Mode S)) : ℂ :=
  ↑(Real.exp (radial z) * u.H (b.decode S z))

def matrix (u : LatticeChart.Chart S s c) (r : ℝ) : Occ S → Occ S → ℂ :=
  entry (kernel b u) r

#print axioms Frame.decode_origin
#print axioms Frame.hbar_pos

end ADM.Quantum.ScaleTT
