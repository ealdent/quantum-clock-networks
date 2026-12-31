import SliceHolonomyCostBase

/-! # The translated physical subspace forces a loop discrepancy -/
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

/-- The speed and size constants are uniform in the anchor, the transport,
the instrument, and the nonzero deformation parameter. -/
theorem patch (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (H : SmoothFamily F) (hp : Periodic F spatial) (ha : horizontal b ∈ EU F spatial)
    (v w : X) :
    ∃ k R : ℝ, 0 < k ∧ 0 < R ∧
      ∀ {T : Transport E} {M : Surface → X → Readout Ω E} {h : ℝ},
        T.Coherent (EU F spatial) M → Nonempty Ω → h ≠ 0 →
        Paired T (EU F spatial) F M h → ∀ m : Marks T (EU F spatial) F M h,
        m.Central → m.Exact → Patch F T M v w b k R := by
  obtain ⟨a,ha₀,ht⟩ := cone (E:=E) H hp ha
  obtain ⟨d,hd,hb⟩ := Events.band H hp ha
  obtain ⟨R,hR,hB⟩ := Events.component_bound H hp hb v w
  have hr (t : ℝ) (h : |t-b| < min a d) : t ∈ Icc (b-d) (b+d) := by
    obtain ⟨h₁,h₂⟩ := abs_lt.mp (h.trans_le (min_le_right _ _))
    constructor <;> linarith
  have hk := lt_min ha₀ hd
  refine ⟨min a d,R,hk,hR,?_⟩
  intro T M h hc hΩ hh rp m hj he
  have hu := ht hc hΩ hh rp m hj he
  refine ⟨hk,hR,fun t h => hB t (hr t h),fun t h => hb t (hr t h),hc,?_⟩
  intro x y s t hs hst
  exact hu x y s t (hs.trans_le (min_le_left _ _))
    (hst.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) (chord_nonneg _ _)))

namespace Patch
variable (p : Patch F T M v w b k R)
include p

/-- A site at the first time is selected by translation. Its cost lower
bound holds through every joint surface for this pair of events. -/
theorem outside (g : Response G c D)
    (hr : |r-b| < k) (ht : |t-b| < k) (hr' : |r| ≤ D) (ht' : |t| ≤ D)
    (hd : 0 < |t-r|) (q : Fixed J τ) (m : Moves J τ (meter F T M O v w r))
    (hx : compress J (meter F T M O v w r x) = G r x)
    (hy : compress J (meter F T M O v w t y) = G t y)
    (hs : |t-r| ≤ k/(4*π)) (hu : 2*R*R*(4*π/k)^3*|t-r|^2 < c/2) :
    ∃ z, Charged F T M O v w k r t z y (c * |t-r| / (4*R)) := by
  obtain ⟨z,hz,hz'⟩ := g.outside hr' ht' hd q m
    (fun _ => (T.horizontalRead M O _).self _) ((T.horizontalRead M O _).self _)
    (p.norm O hr) (p.norm O ht y) hx hy p.speed hs hu
  rw [show c * |t-r| / (4*R) = (c/2 * |t-r|) / (2*R) by ring]
  exact ⟨z,p.charged hr ht hz hz'.le⟩

/-- A stronger version with an exclusion radius d chosen independently of
the elapsed time. This allows d much larger than the minimum cone radius. -/
theorem scan (g : Response G c D)
    (hr : |r-b| < k) (ht : |t-b| < k) (hr' : |r| ≤ D) (ht' : |t| ≤ D)
    (q : Fixed J τ) (m : Moves J τ (meter F T M O v w r))
    (hx : compress J (meter F T M O v w r x) = G r x)
    (hy : compress J (meter F T M O v w t y) = G t y)
    {d : ℝ} (hd : 0 < d) (hs : d ≤ 1/(4*π)) (hδ : |t-r| ≤ k*d)
    (hσ : 0 ≤ σ) (hu : σ + 2*R*R*(4*π*d)^3 < c * |t-r|) :
    ∃ z, d < chord z y ∧ Charged F T M O v w k r t z y (σ / (2*R)) := by
  have hR := p.size
  have h₁ : σ + 2*R*‖meter F T M O v w t y‖*(4*π*d/1)^3 <
      ‖compress J (meter F T M O v w r x) * compress J (meter F T M O v w t y) -
        compress J (meter F T M O v w t y) * compress J (meter F T M O v w r x)‖ := by
    rw [hx,hy,div_one]
    refine (lt_of_le_of_lt ?_ hu).trans_le (g.lower _ _ hr' ht' x y)
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (p.norm O ht y) (show 0 ≤ 2*R by positivity)) (show 0 ≤ (4*π*d)^3 by positivity))
  obtain ⟨z,hz,hz'⟩ := m.outside q (B:=meter F T M O v w t y)
    (fun _ => (T.horizontalRead M O _).self _) ((T.horizontalRead M O _).self _)
    (p.norm O hr) zero_lt_one hd hs hσ x y h₁
  rw [one_mul] at hz
  exact ⟨z,hz,p.charged hr ht (hδ.trans_lt (mul_lt_mul_of_pos_left hz p.speed)) hz'.le⟩

/-- One exact reference event is enough. The site at the later time can
vary arbitrarily and no shift covariance is imposed there. -/
theorem eventually_charged (g : Response G c D) (hr : |r-b| < k) (hr' : |r| < D)
    (q : Fixed J τ) (m : Moves J τ (meter F T M O v w r))
    (hx : compress J (meter F T M O v w r x) = G r x) :
    ∀ᶠ t : ℝ in 𝓝[≠] r, ∀ y, compress J (meter F T M O v w t y) = G t y →
      ∃ z, Charged F T M O v w k r t z y (c * |t-r| / (4*R)) := by
  have sd := Reduction.short_interval g.pos p.speed r R R
  have hD : ∀ᶠ t in 𝓝 r, |t| < D := continuous_abs.continuousAt.eventually (gt_mem_nhds hr')
  have hK : ∀ᶠ t in 𝓝 r, |t-b| < k :=
    (show Continuous (fun t : ℝ => |t-b|) by fun_prop).continuousAt.eventually (gt_mem_nhds hr)
  filter_upwards [self_mem_nhdsWithin,sd.filter_mono nhdsWithin_le_nhds,
    hD.filter_mono nhdsWithin_le_nhds,hK.filter_mono nhdsWithin_le_nhds] with t hne ht htd htk y hy
  exact p.outside g hr htk hr'.le htd.le
    (abs_pos.mpr (sub_ne_zero.mpr (show t ≠ r from hne))) q m hx hy ht.1 ht.2

#print axioms patch
#print axioms outside
#print axioms scan
#print axioms eventually_charged
end Patch
end ADM.Slice.Holonomy
