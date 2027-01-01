import GowdyVolumeUVScaleQuantum
import GowdyVolumeUVPush

/-! # Radial coefficients in a travelling pair of arbitrary charge magnitude -/
noncomputable section
namespace ADM.Gowdy.VolumeUV.Charged
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Product (Word Op Vacuum Space cutoff)
open Weyl (phase phase_add phase_norm phase_zero phase_cont)
open scoped InnerProductSpace ComplexConjugate
open Complex (I)
variable {d j n : ℕ} {a b k t w : ℝ}


def coeff (d j : ℕ) := Mode.root ((j+d).choose d)
def amp (d : ℕ) (z : Labels) (j : ℕ) : ℂ :=
  coeff d j * (z.val.1⁻¹)^(d+1) * (z.val.2/z.val.1)^j

def link (d j : ℕ) : ℂ := Mode.root j * Mode.root (j+d)

def row (d : ℕ) (w b : ℝ) (x : ℕ → ℂ) (j : ℕ) : ℂ :=
  link d j / 2 * x (j-1) - link d (j+1) / 2 * x (j+1) -
    Complex.I * ((j:ℂ)+(d:ℂ)/2) * (w:ℂ) * (Real.exp b:ℂ) * x j

def offset (d : ℕ) (w a b : ℝ) : ℝ := d/2*w*(Real.exp a - Real.exp b)

theorem coeff_zero (j : ℕ) : coeff 0 j = 1 := by simp [coeff,Mode.root]

theorem link_zero (j : ℕ) : link 0 j = j := by simp [link,Mode.root_sq]

theorem amp_zero (z : Labels) (j : ℕ) : amp 0 z j = VolumeUV.ray z j := by
  simp [amp,coeff_zero,VolumeUV.ray_apply]

#print axioms coeff_zero
#print axioms link_zero
#print axioms amp_zero

end ADM.Gowdy.VolumeUV.Charged
