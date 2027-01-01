import SliceHolonomyCostTriangle

/-! # A finite calibration bound when one admissible route is cheap -/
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

/-- For each spacelike pair choose one joint surface and at least one
orientation for which the price stays below the stated linear budget.
No compatibility of these choices across sites is needed. -/
def Cheap (F : Ω → Frame) (T : Transport E) (M : Surface → X → Readout Ω E)
    (O : Surface) (v w : X) (k r t : ℝ) (y : X) (σ : ℝ) : Prop :=
  ∀ z, |t-r| < k * chord z y → ∃ B ∈ EU F spatial, ∃ i j,
    B i = (r,z) ∧ B j = (t,y) ∧
    (price F T M O v w r t y B ≤ σ*|t-r| ∨ price F T M O v w t r z B ≤ σ*|t-r|)

namespace Patch
variable (p : Patch F T M v w b k R)
include p

theorem separation (g : Response G c D)
    (hr : |r-b| < k) (ht : |t-b| < k) (hr' : |r| ≤ D) (ht' : |t| ≤ D)
    (q : Fixed J τ) (m : Moves J τ (meter F T M O v w r))
    (hx : compress J (meter F T M O v w r x) = G r x)
    (hy : compress J (meter F T M O v w t y) = G t y)
    (hσ : 0 ≤ σ) (hlo : Cheap F T M O v w k r t y σ) (hne : r ≠ t) :
    Reduction.gap (c-2*R*σ) k R ≤ |t-r| := by
  have hk := p.speed
  have hm := p.size
  have hd := abs_pos.mpr (sub_ne_zero.mpr hne.symm)
  rw [Reduction.gap]
  rcases le_total (k/(4*π)) |t-r| with hs|hs
  · exact (min_le_left _ _).trans hs
  apply (min_le_right _ _).trans
  apply Real.sqrt_le_iff.mpr
  refine ⟨hd.le,(div_le_iff₀ (by positivity)).mpr ?_⟩
  let P := meter F T M O v w
  have ham (z : X) (hz : |t-r| < k * chord z y) :
      ‖P r z * P t y - P t y * P r z‖ ≤ 2*R*(σ*|t-r|) := by
    obtain ⟨B,hB,i,j,hi,hj,h⟩ := hlo z hz
    obtain ⟨h₁,h₂⟩ := p.cost hr ht hz hB hi hj O
    rcases h with h|h
    · exact h₁.trans (mul_le_mul_of_nonneg_left h (by positivity))
    · exact h₂.trans (mul_le_mul_of_nonneg_left h (by positivity))
  have hub := m.cubic q (B:=P t y) (fun _ => (T.horizontalRead M O _).self _)
    ((T.horizontalRead M O _).self _) (p.norm O hr) hk hd hs (by positivity) ham x
  unfold P at hub
  rw [hx,hy] at hub
  apply le_of_mul_le_mul_right _ hd
  have h₁ := (g.lower _ _ hr' ht' x y).trans hub
  have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (p.norm O ht y)
    (show 0 ≤ 2*R by positivity)) (show 0 ≤ (4*π*|t-r|/k)^3 by positivity)
  rw [show |t-r|^2 * (2*R*R*(4*π/k)^3) * |t-r| = 2*R*R*(4*π*|t-r|/k)^3 by ring]
  linarith only [h₁,h₂]

/-- Even a small nonzero budget permits only finitely many exactly
calibrated times on the patch, provided covariance holds at those times. -/
theorem capacity (g : Response G c D) (q : Fixed J τ) (hσ : 0 ≤ σ) (hs : 2*R*σ < c)
    (m : ∀ r, r ∈ Reduction.accurate G J (meter F T M O v w) D b k →
      Moves J τ (meter F T M O v w r))
    (hlo : ∀ r t, r ∈ Reduction.accurate G J (meter F T M O v w) D b k →
      t ∈ Reduction.accurate G J (meter F T M O v w) D b k → r ≠ t →
      ∀ y, compress J (meter F T M O v w t y) = G t y →
        Cheap F T M O v w k r t y σ) :
    Nonempty (↥(Reduction.accurate G J (meter F T M O v w) D b k) ↪
      Fin (⌊2*D/Reduction.gap (c-2*R*σ) k R⌋₊+1)) := by
  have hd := Reduction.gap_pos (sub_pos.mpr hs) p.speed p.size
  refine ⟨⟨fun r => ⟨⌊(r.val+D)/Reduction.gap (c-2*R*σ) k R⌋₊,Nat.lt_succ_of_le ?_⟩,?_⟩⟩
  · exact Nat.floor_mono (div_le_div_of_nonneg_right
      (by linarith [(abs_le.mp r.property.1).2]) hd.le)
  intro r t he
  have hlt := Reduction.same_bin hd r.property.1 t.property.1 (congrArg Fin.val he)
  apply Subtype.ext
  by_contra hne
  obtain ⟨x,hx⟩ := r.property.2.2
  obtain ⟨y,hy⟩ := t.property.2.2
  exact hlt.not_ge (p.separation g r.property.2.1 t.property.2.1 r.property.1 t.property.1
    q (m _ r.property) hx hy hσ (hlo _ _ r.property t.property hne y hy) hne)

#print axioms separation
#print axioms capacity
end Patch
end ADM.Slice.Holonomy
