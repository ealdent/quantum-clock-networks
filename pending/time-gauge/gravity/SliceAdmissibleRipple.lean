import SliceAdmissibleRippleBound

/-! # Independent tangent increments on one globally admissible perturbation -/
noncomputable section
namespace ADM.Slice.Endpoint.TwoSite.Ripple
open Filter Set
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3600
set_option maxHeartbeats 1000000

variable {Ω : Type} {F : Ω → Frame} {A : Surface}

/-- Uniform room in the open patch for first-jet changes. Neither the position
nor the derivative of A is required to be bounded. -/
def Margin (F : Ω → Frame) (A : Surface) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ p : X, ∀ Z : Jet, ‖Z‖ < δ → jet A p + Z ∈ Multi.common F

theorem Margin.mem (hm : Margin F A) (p : X) : jet A p ∈ Multi.common F := by
  obtain ⟨δ,hδ,h⟩ := hm
  simpa only [add_zero] using h p 0 (by simpa using hδ)

theorem jet_add (ha : ContDiff ℝ ∞ A) (x : X) (k : ℕ) (U W : J) (p : X) :
    jet (A + ripple x k U W) p = jet A p + jet (ripple x k U W) p :=
  Prod.ext rfl (fderiv_add (ha.differentiable (by simp) p)
    ((smooth x k U W).differentiable (by simp) p))

theorem add_left (ha : ContDiff ℝ ∞ A) (x : X) (k : ℕ) (U W : J) :
    jet (A + ripple x k U W) x = (A x,fderiv ℝ A x + U) := by
  rw [jet_add ha,jet_left]
  exact Prod.ext (add_zero (A x)) rfl

theorem add_right (ha : ContDiff ℝ ∞ A) (x : X) (k : ℕ) (U W : J) :
    jet (A + ripple x k U W) (next x k) =
      (A (next x k),fderiv ℝ A (next x k) + W) := by
  rw [jet_add ha,jet_right]
  exact Prod.ext (add_zero (A (next x k))) rfl

theorem right_tendsto (ha : ContDiff ℝ ∞ A) (x : X) (U W : J) :
    Tendsto (fun k => jet (A + ripple x k U W) (next x k)) atTop
      (𝓝 (A x,fderiv ℝ A x + W)) := by
  have hc : Continuous (fun y => (A y,fderiv ℝ A y + W)) :=
    ha.continuous.prodMk ((contDiff_infty_iff_fderiv.mp ha).2.continuous.add continuous_const)
  simpa only [add_right ha,Function.comp_def] using (hc.tendsto x).comp (next_tendsto x)

structure Realizes (F : Ω → Frame) (A : Surface) (x : X) (k : ℕ) (U W : J) : Prop where
  smooth : ContDiff ℝ ∞ (A + ripple x k U W)
  periodic_change : periodic ((A + ripple x k U W) - A)
  patch : ∀ p : X, jet (A + ripple x k U W) p ∈ Multi.common F
  left : jet (A + ripple x k U W) x = (A x,fderiv ℝ A x + U)
  right : jet (A + ripple x k U W) (next x k) =
    (A (next x k),fderiv ℝ A (next x k) + W)

theorem Realizes.fits {x : X} {k : ℕ} {U W : J} (h : Realizes F A x k U W) :
    Fits F x (next x k) (A + ripple x k U W) :=
  ⟨⟨Eventually.of_forall fun _ => h.smooth.contDiffAt,h.patch _⟩,
    ⟨Eventually.of_forall fun _ => h.smooth.contDiffAt,h.patch _⟩⟩

theorem admissible_of_bound (ha : ContDiff ℝ ∞ A) {δ : ℝ}
    (hm : ∀ p : X, ∀ Z : Jet, ‖Z‖ < δ → jet A p + Z ∈ Multi.common F)
    {U W : J} (h : 2 * (‖U‖ + ‖W‖) < δ) (x : X) (k : ℕ) :
    Realizes F A x k U W := by
  refine ⟨ha.add (smooth x k U W),?_,?_,add_left ha x k U W,add_right ha x k U W⟩
  · rw [add_sub_cancel_left]
    exact periodic_ripple x k U W
  · intro p
    rw [jet_add ha]
    exact hm p _ ((jet_bound x k U W p).trans_lt h)

/-- One neighborhood of the pair of increments works for all positions
and all frequencies. -/
theorem admissible (ha : ContDiff ℝ ∞ A) (hm : Margin F A) :
    ∀ᶠ uw in 𝓝 ((0,0) : J × J), ∀ x k, Realizes F A x k uw.1 uw.2 := by
  obtain ⟨δ,hδ,h⟩ := hm
  have hc : Continuous (fun uw : J × J => 2 * (‖uw.1‖ + ‖uw.2‖)) := by fun_prop
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds
    (show 2 * (‖(0 : J)‖ + ‖(0 : J)‖) < δ by simpa using hδ))]
    with uw hu
  exact admissible_of_bound ha h hu

/-- The second site converges to the initial event, while both requested
tangents remain independent. These are actual jets on a single surface per k. -/
theorem approach (ha : ContDiff ℝ ∞ A) (hm : Margin F A) (x : X) :
    ∀ᶠ L in 𝓝 ((fderiv ℝ A x,fderiv ℝ A x) : J × J), ∃ T : ℕ → Surface,
      (∀ k, ContDiff ℝ ∞ (T k) ∧ periodic (T k - A) ∧
        (∀ p : X, jet (T k) p ∈ Multi.common F) ∧ SlopeSeparated x (next x k) ∧
        jet (T k) x = (A x,L.1)) ∧
      Tendsto (fun k => jet (T k) (next x k)) atTop (𝓝 (A x,L.2)) := by
  let D := fderiv ℝ A x
  have hc : Continuous (fun L : J × J => (L.1 - D,L.2 - D)) := by fun_prop
  have ht : Tendsto (fun L : J × J => (L.1 - D,L.2 - D)) (𝓝 (D,D)) (𝓝 (0,0)) := by
    simpa using hc.tendsto (D,D)
  filter_upwards [ht.eventually (admissible ha hm)] with L h
  refine ⟨fun k => A + ripple x k (L.1 - D) (L.2 - D),fun k =>
    ⟨(h x k).smooth,(h x k).periodic_change,(h x k).patch,separated x k,?_⟩,?_⟩
  · simpa only [D,add_sub_cancel] using (h x k).left
  · simpa only [D,add_sub_cancel] using right_tendsto ha x (L.1 - D) (L.2 - D)

#print axioms add_left
#print axioms add_right
#print axioms right_tendsto
#print axioms admissible
#print axioms approach
end ADM.Slice.Endpoint.TwoSite.Ripple
