import TorusClipPack
import TorusAntiWickLattice

/-! # Arbitrary circular labels in a common neighborhood of gravitational data -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site)
open TensorForm (Index)
open LatticeAtlas (Sequence envelope loss lighter site)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1200000

variable {s c a : ℝ} {d : State} {u : Atlas s c}

open AntiWick.Infinite (AllMode embed)
open LatticeCharge (idx)
abbrev Labels := AllMode → ℂ
variable (b : ScaleTT.Frame) (ρ : TorusQuantum.Width)

def sumLabel (z : Labels) (i : Site) := z (.inr (i,true)) + z (.inr (i,false))
def diffLabel (z : Labels) (i : Site) := z (.inr (i,true)) - z (.inr (i,false))

/-- Raw labels are converted to the normalized coordinates of the chart.
No decay, summability or positivity of the unit m is assumed. -/
def rawQ (m : ℝ) (z : Labels) : Slots :=
  (fun i => Real.sqrt 2 * m / ρ.val * (z (.inl i)).re,
   fun i j => (m / b.width i * (if j = 0 then (sumLabel z i).re else (diffLabel z i).im))
     / envelope (idx i 0))

def rawP (m : ℝ) (z : Labels) : Slots :=
  (fun i => Real.sqrt 2 * m * ρ.val * (z (.inl i)).im,
   fun i j => (m * b.width i * (if j = 0 then (sumLabel z i).im else -(diffLabel z i).re))
     / envelope (idx i 0))

def data (ha : 0 < a) (m r : ℝ) (z : Labels) : State :=
  (r, bound ha (rawQ b ρ m z), bound ha (rawP b ρ m z))

theorem data_mem (ha : 0 < a) {r : ℝ} (hr : |r-s| ≤ a) (m : ℝ) (z : Labels) :
    data b ρ ha m r z ∈ domain s a := domain_bound ha hr _ _

theorem data_zero (ha : 0 < a) (r : ℝ) (z : Labels) :
    data b ρ ha 0 r z = (r,0,0) := by
  have hq : rawQ b ρ 0 z = 0 := by ext <;> simp [rawQ]
  have hp : rawP b ρ 0 z = 0 := by ext <;> simp [rawP]
  rw [data,hq,hp,bound_zero]

#print axioms data_mem
#print axioms data_zero

end ADM.Quantum.TorusAtlas.Clip
