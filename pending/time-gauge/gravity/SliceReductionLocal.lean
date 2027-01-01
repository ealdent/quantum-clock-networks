import SliceReductionOutside

/-! # Isolation of exact physical calibrations for bounded local fields -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Reduction
open scoped InnerProduct Real
open ContinuousLinearMap Pair LocalAction.Torus
variable {E F : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {J : E →ₗᵢ[ℂ] F} {T : X → (F →ₗᵢ[ℂ] F)}
variable {G : ℝ → X → Op E} {c D k M N r t d : ℝ}
  {A : X → Op F} {B : Op F} {x y : X}

variable {P : ℝ → X → Op F} {b : ℝ}

/-- Every calibration set for a second site has an isolated
point at any exact reference reading with the translation constraint. -/
theorem Response.eventually_wrong (g : Response G c D)
    (hr : |r| < D) (q : Fixed J T) (m : Moves J T (P r))
    (hp : Events.Local P b k M) (hr' : |r-b| < k)
    (h₁ : compress J (P r x) = G r x) :
    ∀ᶠ t : ℝ in 𝓝[≠] r, ∀ y, compress J (P t y) ≠ G t y := by
  have sd := short_interval g.pos hp.speed r M M
  have hD : ∀ᶠ t in 𝓝 r, |t| < D := continuous_abs.continuousAt.eventually (gt_mem_nhds hr)
  have hK : ∀ᶠ t in 𝓝 r, |t-b| < k :=
    (show Continuous (fun t : ℝ => |t-b|) by fun_prop).continuousAt.eventually (gt_mem_nhds hr')
  filter_upwards [self_mem_nhdsWithin,sd.filter_mono nhdsWithin_le_nhds,
    hD.filter_mono nhdsWithin_le_nhds,hK.filter_mono nhdsWithin_le_nhds] with t hne ht htd htk y he
  have htr := abs_pos.mpr (sub_ne_zero.mpr (show t ≠ r from hne))
  obtain ⟨z,hz,hz'⟩ := g.outside hr.le htd.le htr q m (hp.self r) (hp.self t y)
    (hp.bound r hr') (hp.bound t htk y) h₁ he hp.speed ht.1 ht.2
  rw [(hp.commute z y r t hr' hz).eq,sub_self,norm_zero] at hz'
  exact (mul_pos (half_pos g.pos) htr).not_ge hz'.le

theorem Response.no_accumulation (g : Response G c D)
    (hr : |r| < D) (q : Fixed J T) (m : Moves J T (P r))
    (hp : Events.Local P b k M) (hr' : |r-b| < k)
    (h₁ : compress J (P r x) = G r x) :
    ¬ ∃ᶠ t : ℝ in 𝓝[≠] r, ∃ y, compress J (P t y) = G t y := by
  intro he
  obtain ⟨t,⟨y,ht⟩,hn⟩ := (he.and_eventually (g.eventually_wrong hr q m hp hr' h₁)).exists
  exact hn _ ht
#print axioms Response.eventually_wrong
#print axioms Response.no_accumulation

end Reduction

end ADM.Slice
