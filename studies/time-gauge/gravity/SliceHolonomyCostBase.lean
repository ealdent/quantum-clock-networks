import SliceHolonomy
import SliceReductionVacuum

/-! # Cost of a noncommuting response in the anchored metric -/
noncomputable section
namespace ADM.Slice.Holonomy
open Pair Filter Set
open ContinuousMeter (Readout SmoothFamily)
open LocalAction.Torus (EU Periodic spatial chord chord_nonneg)
open Events (component component_local)
open Reduction (Fixed Moves Response)
open scoped Topology ContDiff InnerProductSpace Real
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4200
set_option maxHeartbeats 1800000

variable {E W Ω : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
  [TopologicalSpace Ω] [CompactSpace Ω]
  {F : Ω → Frame} {M : Surface → X → Readout Ω E} {T : Transport E}
  {O B : Surface} {h b k R r t c D σ : ℝ} {x y z v w : X}
  {G : ℝ → X → Op W} {J : W →ₗᵢ[ℂ] E} {τ : X → (E →ₗᵢ[ℂ] E)}

/-- Metric component transported from a horizontal representative to O. -/
abbrev meter (F : Ω → Frame) (T : Transport E) (M : Surface → X → Readout Ω E)
    (O : Surface) (v w : X) :=
  Events.reading F (T.horizontalRead M O) v w

/-- Action of the loop from the second measurement at time t, through B,
the first slice at r and the anchor O, back to the second measurement. -/
def price (F : Ω → Frame) (T : Transport E) (M : Surface → X → Readout Ω E)
    (O : Surface) (v w : X) (r t : ℝ) (y : X) (B : Surface) : ℝ :=
  let Y := (M (horizontal t) y).avg (Events.component F t y v w)
  let J := T.around O (horizontal r) B (horizontal t)
  ‖Y * J - J * Y‖

theorem price_eq :
    price F T M O v w r t y B =
      ‖meter F T M O v w t y -
        T.detour O (horizontal r) B (horizontal t)
          ((M (horizontal t) y).avg (Events.component F t y v w))‖ :=
  (T.disagreement O (horizontal r) B (horizontal t) _).symm

/-- The cost applies on every common surface, including other labels and
slopes. Existence with the stronger horizontal jet conditions is explicit. -/
structure Charged (F : Ω → Frame) (T : Transport E) (M : Surface → X → Readout Ω E)
    (O : Surface) (v w : X) (k r t : ℝ) (z y : X) (σ : ℝ) : Prop where
  spacelike : |t-r| < k * chord z y
  realized : ∃ B ∈ EU F spatial, jet B z = jet (horizontal r) z ∧
      jet B y = jet (horizontal t) y
  every : ∀ (B : Surface), B ∈ EU F spatial → ∀ i j, B i = (r,z) → B j = (t,y) →
      σ ≤ price F T M O v w r t y B ∧ σ ≤ price F T M O v w t r z B

/-- A common bound for all readouts and all spatial locations. No
regularity of the transport at different times is assumed. -/
structure Patch (F : Ω → Frame) (T : Transport E) (M : Surface → X → Readout Ω E)
    (v w : X) (b k R : ℝ) : Prop where
  speed : 0 < k
  size : 0 < R
  bound : ∀ t, |t-b| < k → ∀ x, ‖Events.component F t x v w‖ ≤ R
  fits : ∀ t, |t-b| < k → horizontal t ∈ EU F spatial
  coherent : T.Coherent (EU F spatial) M
  via : ViaCone F T M b k

namespace Patch
variable (p : Patch F T M v w b k R)

include p

theorem norm (O : Surface) (ht : |t-b| < k) (y : X) :
    ‖meter F T M O v w t y‖ ≤ R :=
  ((T.horizontalRead M O (t,y)).avg_norm _).trans (p.bound t ht y)

theorem cost (hr : |r-b| < k) (ht : |t-b| < k) (hz : |t-r| < k * chord z y)
    (hb : B ∈ EU F spatial) {i j : X} (hx : B i = (r,z)) (hy : B j = (t,y))
    (O : Surface) :
    let P := meter F T M O v w
    ‖P r z * P t y - P t y * P r z‖ ≤ 2 * R * price F T M O v w r t y B ∧
    ‖P r z * P t y - P t y * P r z‖ ≤ 2 * R * price F T M O v w t r z B := by
  have hx' := component_local F r z v w
  have hy' := component_local F t y v w
  constructor
  · refine (p.via.loop_bound p.coherent O hr hz hx' hy' hb hx hy).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (p.norm O hr z)
      (by norm_num)) (norm_nonneg _)
  · refine (p.via.loop_bound_symm p.coherent O hr hz hx' hy' hb hx hy).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (p.norm O ht y)
      (by norm_num)) (norm_nonneg _)

theorem charged (hr : |r-b| < k) (ht : |t-b| < k) (hz : |t-r| < k * chord z y)
    (hσ : let P := meter F T M O v w
          σ ≤ ‖P r z * P t y - P t y * P r z‖) :
    Charged F T M O v w k r t z y (σ / (2*R)) := by
  obtain ⟨_,_,B,hB,hx,hy,_⟩ := p.via z y r t hr hz
  refine ⟨hz,⟨B,hB,hx,hy⟩,?_⟩
  intro C hC i j hi hj
  obtain ⟨hu,hv⟩ := p.cost hr ht hz hC hi hj O
  have hR := p.size
  exact ⟨(div_le_iff₀' (by positivity)).mpr (hσ.trans hu),
    (div_le_iff₀' (by positivity)).mpr (hσ.trans hv)⟩

/-- Direct calibration in the same Hilbert space. Every calibrated
spacelike pair forces a cost, without shifts or a search over sites. -/
theorem direct {Y : ℝ → X → Op E} (g : Response Y c D)
    (hr : |r-b| < k) (ht : |t-b| < k) (hr' : |r| ≤ D) (ht' : |t| ≤ D)
    (hz : |t-r| < k * chord z y) (hx : meter F T M O v w r z = Y r z)
    (hy : meter F T M O v w t y = Y t y) :
    Charged F T M O v w k r t z y (c * |t-r| / (2*R)) := by
  apply p.charged hr ht hz
  dsimp only
  rw [hx,hy]
  exact g.lower r t hr' ht' z y

#print axioms norm
#print axioms cost
#print axioms charged
#print axioms direct
end Patch
#print axioms price_eq
end ADM.Slice.Holonomy
