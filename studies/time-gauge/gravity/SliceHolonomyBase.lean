import SliceEventsAction

/-! # Unitary comparisons without a composition law -/
noncomputable section
namespace ADM.Slice.Holonomy
open Pair Filter Set
open ContinuousMeter (Readout N SmoothFamily)
open Endpoint.TwoSite (FitsAt Pulses periodic)
open LocalAction (ClassData Stays LawAt)
open scoped Topology ContDiff InnerProductSpace
set_option synthInstance.maxHeartbeats 340000
set_option synthInstance.maxSize 4200
set_option maxHeartbeats 1700000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {A G : Surface} {U : Set Surface}
  {𝒟 : Submodule ℂ (Surface → E)} {K L R : Module.End ℂ ↥𝒟}
  {x y : X} {P Q : X → ℝ} {l : Cov} {μ ν : V →L[ℝ] ℝ} {v : E}

/-- A preferred comparison for each pair. Closed triangles can have
arbitrary holonomy. No topology on the space of surfaces is used. -/
structure Transport (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  move : Surface → Surface → E ≃ₗᵢ[ℂ] E
  refl : ∀ (A : Surface) (v : E), move A A v = v
  undo : ∀ (A G : Surface) (v : E), move A G (move G A v) = v

namespace Transport
variable (T : Transport E)

/-- Reference at A. The value at G is transported along the designated
comparison of A with G. This section is radial, in general not parallel. -/
def ray (A : Surface) (v : E) (G : Surface) : E := T.move G A v

def across (A G : Surface) (L : Op E) : Op E :=
  (T.move A G).toLinearIsometry.toContinuousLinearMap.comp
    (L.comp (T.move G A).toLinearIsometry.toContinuousLinearMap)

theorem across_apply (A G : Surface) (L : Op E) (v : E) :
    T.across A G L v = T.move A G (L (T.move G A v)) := rfl

theorem across_mul (A G : Surface) (L R : Op E) :
    T.across A G (L*R) = T.across A G L * T.across A G R := by
  ext v
  simp only [across_apply,ContinuousLinearMap.mul_apply,T.undo]

theorem across_injective (A G : Surface) : Function.Injective (T.across A G) := by
  intro L R he
  ext v
  have hv := congrArg (fun W : Op E => W (T.move A G v)) he
  simp only [across_apply,T.undo] at hv
  exact (T.move A G).injective hv

theorem across_commute (A G : Surface) (L R : Op E) :
    Commute (T.across A G L) (T.across A G R) ↔ Commute L R := by
  unfold Commute SemiconjBy
  rw [← T.across_mul,← T.across_mul,(T.across_injective A G).eq_iff]

/-- The loop at A follows A → G → O → A. -/
def loop (O A G : Surface) : Op E :=
  (T.move A O).toLinearIsometry.toContinuousLinearMap.comp
    ((T.move O G).toLinearIsometry.toContinuousLinearMap.comp
      (T.move G A).toLinearIsometry.toContinuousLinearMap)

theorem loop_apply (O A G : Surface) (v : E) :
    T.loop O A G v = T.move A O (T.move O G (T.move G A v)) := rfl

variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω] [CompleteSpace E]
  {F : Ω → Frame} {M : Surface → X → Readout Ω E}
  {k : ℂ} {h : ℝ} {p u : C(Ω,ℝ)}

/-- For coincident events only, the direct comparison intertwines the two
meters. It need not intertwine readings at any other events. -/
def Coherent (U : Set Surface) (M : Surface → X → Readout Ω E) : Prop :=
  ∀ A ∈ U, ∀ G ∈ U, ∀ x y, A x = G y → ∀ p v,
    T.move A G ((M G y).avg p v) = (M A x).avg p (T.move A G v)

variable {T}

theorem Coherent.eq (hc : T.Coherent U M) (ha : A ∈ U) (hg : G ∈ U)
    (he : A x = G y) (p : C(Ω,ℝ)) :
    T.across A G ((M G y).avg p) = (M A x).avg p := by
  ext v
  rw [across_apply,hc A ha G hg x y he,T.undo]

/-- Exact obstruction to comparing two representatives via a third surface.
The two direct transports to O need not agree on all vectors. -/
theorem Coherent.loop_iff (hc : T.Coherent U M) (ha : A ∈ U) (hg : G ∈ U)
    (he : A x = G y) (O : Surface) (p : C(Ω,ℝ)) :
    T.across O A ((M A x).avg p) = T.across O G ((M G y).avg p) ↔
      Commute ((M A x).avg p) (T.loop O A G) := by
  constructor
  · intro h
    change _ * _ = _ * _
    apply ContinuousLinearMap.ext
    intro v
    have hv := congrArg (fun W : Op E => T.move A O (W (T.move O G (T.move G A v)))) h
    simp only [across_apply,T.undo] at hv
    simpa only [ContinuousLinearMap.mul_apply,loop_apply,hc G hg A ha y x he.symm] using hv
  · intro h
    ext v
    have hv := congrArg (fun W : Op E => T.move O A (W (T.move A G (T.move G O v)))) h.eq
    simp only [ContinuousLinearMap.mul_apply,loop_apply,T.undo,hc G hg A ha y x he.symm] at hv
    exact hv

theorem Coherent.commute (hc : T.Coherent U M) (ha : A ∈ U) (hg : G ∈ U)
    (hx : A x = G x) (hy : A y = G y) (p u : C(Ω,ℝ)) :
    Commute ((M A x).avg p) ((M A y).avg u) ↔
      Commute ((M G x).avg p) ((M G y).avg u) := by
  rw [← hc.eq ha hg hx,← hc.eq ha hg hy,T.across_commute]

#print axioms across_commute
#print axioms Coherent.loop_iff
#print axioms Coherent.commute
end Transport
end ADM.Slice.Holonomy
