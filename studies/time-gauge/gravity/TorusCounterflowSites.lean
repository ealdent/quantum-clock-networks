import TorusSector
import TorusWaveRead

/-! # Number states with a single short-wavelength quantum carrying the entire compensating charge -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Packet.Counterflow
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open MeasureTheory TorusSpace
open Charge (outside wave budget radius)
open Sector (Supported carrier carrier_iff Restricted vacuumSet)
open TorusAtlas.Clip.Defect (Escaped Regular)
open TorusAtlas.Clip.Boundary (particles)
open TorusRead (balanced balanced_unit)
open TorusAtlas (Atlas Ball Coord)
open TorusAtlas.Clip (Window domain domain_iff)
open Chart (canonical)
variable {s c a r h : ℝ} {u : Atlas s c}

def axisN (n : ℕ) : Site :=
  (⟨fun j => if j = 0 then ((n:ℤ)+2) else 0,Or.inl (by dsimp; omega)⟩,0)

def low (b : Bool) : AllMode := .inr (axis 0,b)
def high (n : ℕ) (b : Bool) : AllMode := .inr (axisN n,!b)
def occ (n : ℕ) (b : Bool) : AllOcc := high n b ::ₘ ((n+2) • {low b} : AllOcc)

theorem different (n : ℕ) : axisN n ≠ axis 0 := by
  intro he
  have h := congrArg (fun i : Site => i.1.val 0) he
  simp only [axisN,axis,if_true] at h
  omega

theorem zero (n : ℕ) (b : Bool) : momentum (occ n b) = 0 := by
  funext j
  cases b <;> by_cases hj : j = 0 <;>
    simp [momentum,occ,high,low,component,axisN,axis,hj,Multiset.map_nsmul,
      Multiset.sum_nsmul] <;> ring

theorem outside_flip (n : ℕ) (S : Finset Site) (j : I) (h : ℝ) :
    outside S j (h,occ n false) = -outside S j (h,occ n true) := by
  by_cases h1 : axisN n ∈ S <;> by_cases h2 : axis 0 ∈ S <;>
    simp [outside,occ,high,low,Charge.omitted,component,h1,h2,Multiset.map_nsmul,
      Multiset.sum_nsmul]
  ring

theorem occ_ne (n : ℕ) : occ n true ≠ occ n false := by
  intro he
  have h : high n true ∈ occ n false := he ▸ Multiset.mem_cons_self _ _
  simp [occ,high,low,different n,Multiset.mem_nsmul] at h

def packet (n : ℕ) (b : Bool) := ket (occ n b) (zero n b)

theorem orthogonal (n : ℕ) : ⟪packet n true,packet n false⟫_ℂ = 0 := by
  change ⟪basis AllMode (occ n true),basis AllMode (occ n false)⟫_ℂ = 0
  rw [orthonormal_iff_ite.mp (basis AllMode).orthonormal,if_neg (occ_ne n)]

#print axioms zero
#print axioms outside_flip
#print axioms orthogonal

end ADM.Quantum.AntiWick.Infinite.Packet.Counterflow
