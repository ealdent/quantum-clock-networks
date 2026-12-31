import SliceConeSpanPair
import SliceConeSpanGrid

/-! # Quantitative two-event reach on a spatial torus, including shrinking separation -/
noncomputable section
namespace ADM.Slice.LocalAction.Torus
open Filter Set ContinuousMeter Endpoint.TwoSite
open scoped Topology ContDiff Real
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1500000

/-- Any additional event has at most one grid site closer than half
the separation. This version needs no choice of coordinates on the quotient. -/
theorem grid_unique_near {n : ℕ} (z x : X) {p q : Fin 3 → Fin n}
    (hp : chord x (z + grid n p) < 1 / (π * (n:ℝ)) / 2)
    (hq : chord x (z + grid n q) < 1 / (π * (n:ℝ)) / 2) : p = q := by
  by_contra h
  have hd := (grid_translate z h).trans
    (chord_triangle (z + grid n p) x (z + grid n q))
  rw [chord_symm _ x] at hd
  linarith

/-- An entire translated array can be tested with one bound on the time
gap. The realizing embedded lift may depend on the selected ordered pair. -/
theorem EU.grid_cone {Ω : Type} [TopologicalSpace Ω] {F : Ω → Frame} {b : ℝ}
    (H : SmoothFamily F) (hper : Periodic F spatial) (ha : horizontal b ∈ EU F spatial) :
    ∃ k : ℝ, 0 < k ∧ ∀ (n : ℕ) (z : X) (p q : Fin 3 → Fin n), p ≠ q →
      ∀ u t : ℝ, |u-b| < k → |t-u| < k / (π * (n:ℝ)) →
        ∃ B ∈ EU F spatial,
          jet B (z + grid n p) = jet (horizontal u) (z + grid n p) ∧
          jet B (z + grid n q) = jet (horizontal t) (z + grid n q) := by
  obtain ⟨k,hk,h⟩ := EU.cone_near H hper ha
  refine ⟨k,hk,fun n z p q hne u t hu ht => h _ _ u t hu ?_⟩
  have hb := mul_le_mul_of_nonneg_left (grid_translate z hne) hk.le
  rw [← mul_div_assoc,mul_one] at hb
  exact ht.trans_le hb

open Quantum.TorusAtlas (Atlas Gauge)
open Quantum.TorusAtlas.Clip (Window)
open EinsteinBand

/-- Every interior horizontal slice of the vacuum shape family admits this
uniform separation bound, in both time directions. -/
theorem EU.band_cone {s c a b : ℝ} {v : Atlas s c}
    (w : Window v a) (g : Gauge v) (hb : |b| < a) :
    ∃ k : ℝ, 0 < k ∧ ∀ (x y : X) (u t : ℝ), |u-b| < k → |t-u| < k * chord x y →
      ∃ B ∈ EU (frames w g) spatial,
        jet B x = jet (horizontal u) x ∧ jet B y = jet (horizontal t) y :=
  EU.cone_near (family w g) (band_periodic w g) (EU.band_horizontal w g hb)

#print axioms grid_unique_near
#print axioms EU.grid_cone
#print axioms EU.band_cone

end ADM.Slice.LocalAction.Torus
