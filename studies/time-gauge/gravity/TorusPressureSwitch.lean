import TorusPressureRaw
import TorusPressureMask

/-! # The six sign and zero replacements isolate the chosen slots -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.Pressure
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site idx)
open AntiWick.Infinite
open TensorForm (Index)
open LatticeAtlas (Sequence envelope loss lighter site)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1200000

variable {s c a : ℝ} {d : State} {u : Atlas s c}
variable (b : ScaleTT.Frame) (ρ : TorusQuantum.Width)

theorem single_sign {r : ℝ} (hr : r = 1 ∨ r = -1 ∨ r = 0) (x : ℝ) :
    single a (r * x) = r * single a x := by
  rcases hr with rfl|rfl|rfl <;> simp [single,radial]

theorem pair_sign {t : ℝ} (ht : t = 1 ∨ t = -1 ∨ t = 0) (v : Plane) :
    pair a (t • v) = t • pair a v := by
  rcases ht with rfl|rfl|rfl
  · simp
  · funext i
    simp [pair,sqLength,radial]
  · simp

theorem switch_bound (ha : 0 < a) (g : Fin 5) (j : Site) {r t : ℝ}
    (hr : r = 1 ∨ r = -1 ∨ r = 0) (ht : t = 1 ∨ t = -1 ∨ t = 0) (x : Slots) :
    bound ha (switch g j r t x) = mask g j r t (bound ha x) := by
  apply Prod.ext
  · funext i
    rw [mask_hom,bound_hom,bound_hom,switch]
    simp only
    split
    · exact single_sign hr _
    · rfl
  · ext i
    rw [mask_site,bound_wave,bound_wave,switch]
    simp only
    split
    · rw [pair_sign ht]; rfl
    · rfl

#print axioms switch_bound

end ADM.Quantum.TorusAtlas.Clip.Pressure
