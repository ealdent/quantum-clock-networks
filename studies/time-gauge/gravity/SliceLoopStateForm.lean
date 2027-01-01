import SliceLoopStateBase

/-! # The state estimate on every admissible joint surface -/
noncomputable section
namespace ADM.Slice.Holonomy.State
open Pair Filter Set
open ContinuousMeter (Readout SmoothFamily)
open LocalAction.Torus (EU Periodic spatial chord chord_nonneg)
open Events (component component_local)
open Reduction (Fixed Moves Response)
open ContinuousLinearMap (adjoint)
open scoped Topology ContDiff InnerProductSpace InnerProduct Real
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4200
set_option maxHeartbeats 1800000

variable {E W Ω : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
  [TopologicalSpace Ω] [CompactSpace Ω]
  {F : Ω → Frame} {M : Surface → X → Readout Ω E} {T : Transport E}
  {O B : Surface} {h b k R r t c D σ : ℝ} {x y z v w : X}
  {ξ : W} {u : E} {G : ℝ → Op W} {U : Set W} {J : W →ₗᵢ[ℂ] E} {τ : X → (E →ₗᵢ[ℂ] E)}

/-- Both readings live at the reference slice, including the later one. -/
abbrev observed (F : Ω → Frame) (T : Transport E) (M : Surface → X → Readout Ω E)
    (v w : X) (r : ℝ) := meter F T M (horizontal r) v w

/-- Vectors used in the state estimate. The set need not contain a ball
in the ambient space, or even have dense linear span. -/
def cloud (X : X → Op E) (u : E) : Set E := insert u (range (fun z => X z u))

/-- The two vector errors do not act on the second-time observable or
on the whole unit sphere. -/
theorem form (p : Patch F T M v w b k R)
    (hr : |r-b| < k) (ht : |t-b| < k) (hz : |t-r| < k * chord z y)
    (hb : B ∈ EU F spatial) {i j : X} (hx : B i = (r,z)) (hy : B j = (t,y))
    (u : E) :
    let P := observed F T M v w r
    skew (P r z u) (P t y u) ≤
      2*R*‖u‖ * (error T r B t (P r z u) + R*error T r B t u) := by
  let A := horizontal r
  let G := horizontal t
  let Y := (M G y).avg (Events.component F t y v w)
  let W := T.across A B (T.across B G Y)
  have hc := p.coherent.detour_commute (x:=z) (y:=y) (p.fits r hr) hb (p.fits t ht)
    hx hy (p.via.joint p.coherent hr hz (component_local F r z v w)
      (component_local F t y v w) hb hx hy) A
  have he : T.detour A A B G Y = W := by
    ext ξ
    rw [Transport.detour,Transport.across_apply,T.refl,T.refl]
  change Commute (observed F T M v w r r z) (T.detour A A B G Y) at hc
  rw [he] at hc
  have hw : IsSelfAdjoint W := (T.channel A B (T.channel B G (M G y))).self _
  have hY : ‖Y‖ ≤ R := ((M G y).avg_norm _).trans (p.bound _ ht _)
  refine skew_forward (Y:=Y) (U:=T.move G A) (V:=forward T r B t) ?_ ?_
    ((T.horizontalRead M A _).self _) hw hc p.size.le (p.norm _ hr z) hY u
  · intro a
    change T.move G A (T.across A G Y a) = _
    rw [Transport.across_apply,T.undo]
  · intro a
    change forward T r B t (T.across A B (T.across B G Y) a) = _
    simp only [forward_apply,Transport.across_apply,A,G,T.undo]

/-- At least one of the tested vectors has a discrepancy of linear size.
This statement is uniform in the choice of route through B. -/
theorem detects (p : Patch F T M v w b k R)
    (hr : |r-b| < k) (ht : |t-b| < k) (hz : |t-r| < k * chord z y)
    (hb : B ∈ EU F spatial) {i j : X} (hx : B i = (r,z)) (hy : B j = (t,y))
    (hsk : let P := observed F T M v w r
           2*R*‖u‖*(1+R)*σ < skew (P r z u) (P t y u)) :
    σ < error T r B t u ∨ σ < error T r B t (observed F T M v w r r z u) := by
  by_contra! h
  have hR := p.size
  refine hsk.not_ge ((form p hr ht hz hb hx hy u).trans ?_)
  rw [mul_assoc (2*R*‖u‖),add_mul,one_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add h.2 (mul_le_mul_of_nonneg_left h.1 hR.le))
    (by positivity)

#print axioms form
#print axioms detects
end ADM.Slice.Holonomy.State
