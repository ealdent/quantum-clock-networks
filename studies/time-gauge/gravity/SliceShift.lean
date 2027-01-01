import SliceShiftMultiplier

/-! # Covariant bounded readings for the translation group -/
noncomputable section
namespace ADM.Slice.Shift
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace BoundedContinuousFunction
set_option maxHeartbeats 900000

/-- The Heisenberg translates of a bounded continuous complex multiplication
operator are exactly multiplication by the translated symbol. -/
def translated (t : ℝ) (f : ℝ →ᵇ ℂ) : ℝ →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun r => f (r+t))
    (f.continuous.comp (continuous_id.add continuous_const)) ‖f‖
    (fun r => f.norm_coe_le_norm (r+t))

@[simp] theorem translated_apply (t : ℝ) (f : ℝ →ᵇ ℂ) (r : ℝ) :
    translated t f r = f (r+t) := rfl

theorem covariance (t : ℝ) (f : ℝ →ᵇ ℂ) :
    unitary (-t) * multiplier f * unitary t = multiplier (translated t f) := by
  refine ContinuousLinearMap.ext fun ψ => Lp.ext ?_
  change ⇑(U (-t) (multiplier f (U t ψ))) =ᵐ[volume] ⇑(multiplier (translated t f) ψ)
  have hp := (measurePreserving_sub_right volume (-t)).quasiMeasurePreserving
  filter_upwards [U_ae (-t) (multiplier f (U t ψ)), hp.ae (multiplier_ae f (U t ψ)),
    hp.ae (U_ae t ψ), multiplier_ae (translated t f) ψ] with r h hM hU hv
  rw [h, hM, hU, hv, translated_apply, sub_neg_eq_add, add_sub_cancel_right]

variable (f : ℝ → ℝ) (hf : Continuous f) (hb : ∃ C : ℝ, ∀ r, |f r| ≤ C)

def realSymbol : ℝ →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun r => (f r : ℂ))
    (Complex.continuous_ofReal.comp hf) hb.choose
    (fun x => by rw [Complex.norm_real, Real.norm_eq_abs]; exact hb.choose_spec x)

@[simp] theorem realSymbol_apply (r : ℝ) : realSymbol f hf hb r = (f r : ℂ) := rfl

def meter : H →L[ℂ] H := multiplier (realSymbol f hf hb)

theorem meter_ae (ψ : H) :
    ⇑(meter f hf hb ψ) =ᵐ[volume] fun r => (f r : ℂ) * ψ r :=
  multiplier_ae _ _

theorem meter_selfAdjoint : IsSelfAdjoint (meter f hf hb) := by
  change ContinuousLinearMap.adjoint (multiplier (realSymbol f hf hb)) = _
  rw [multiplier_adjoint]
  have h : star (realSymbol f hf hb) = realSymbol f hf hb := by
    ext r
    rw [BoundedContinuousFunction.star_apply, realSymbol_apply, Complex.star_def,
      Complex.conj_ofReal]
  rw [h]
  rfl

theorem meter_norm_le {C : ℝ} (h : ∀ x, |f x| ≤ C) : ‖meter f hf hb‖ ≤ C := by
  rw [meter, multiplier_norm, BoundedContinuousFunction.norm_le_of_nonempty]
  intro x
  rw [realSymbol_apply, Complex.norm_real, Real.norm_eq_abs]
  exact h x

def view (t : ℝ) (f : ℝ → ℝ) (hf : Continuous f) (hb : ∃ C : ℝ, ∀ r, |f r| ≤ C) :
    H →L[ℂ] H := unitary (-t) * meter f hf hb * unitary t

theorem view_multiplier (t : ℝ) (f : ℝ → ℝ) (hf : Continuous f)
    (hb : ∃ C : ℝ, ∀ r, |f r| ≤ C) :
    view t f hf hb = multiplier (translated t (realSymbol f hf hb)) :=
  covariance _ _

theorem view_eq (t : ℝ) (f : ℝ → ℝ) (hf : Continuous f)
    (hb : ∃ C : ℝ, ∀ r, |f r| ≤ C) :
    view t f hf hb = meter (fun r => f (r+t)) (hf.comp (continuous_id.add continuous_const))
      ⟨hb.choose, fun r => hb.choose_spec (r+t)⟩ :=
  view_multiplier _ _ _ _

theorem view_ae (t : ℝ) (f : ℝ → ℝ) (hf : Continuous f)
    (hb : ∃ C : ℝ, ∀ r, |f r| ≤ C) (ψ : H) :
    ⇑(view t f hf hb ψ) =ᵐ[volume] fun r => (f (r+t) : ℂ) * ψ r := by
  rw [view_eq]
  exact meter_ae _ _ _ _

theorem view_selfAdjoint (t : ℝ) (f : ℝ → ℝ) (hf : Continuous f)
    (hb : ∃ C : ℝ, ∀ r, |f r| ≤ C) : IsSelfAdjoint (view t f hf hb) := by
  rw [view_eq]
  exact meter_selfAdjoint _ _ _

theorem view_commute (t s : ℝ) (f : ℝ → ℝ) (hf : Continuous f)
    (hb : ∃ C : ℝ, ∀ r, |f r| ≤ C) (g : ℝ → ℝ) (hg : Continuous g)
    (hc : ∃ C : ℝ, ∀ r, |g r| ≤ C) : Commute (view t f hf hb) (view s g hg hc) := by
  rw [view_multiplier, view_multiplier]
  exact multiplier_commute _ _

theorem view_eq_iff (t s : ℝ) (f : ℝ → ℝ) (hf : Continuous f)
    (hb : ∃ C : ℝ, ∀ r, |f r| ≤ C) (g : ℝ → ℝ) (hg : Continuous g)
    (hc : ∃ C : ℝ, ∀ r, |g r| ≤ C) :
    view t f hf hb = view s g hg hc ↔ ∀ r, f (r+t) = g (r+s) := by
  rw [view_multiplier, view_multiplier, multiplier_injective.eq_iff]
  constructor
  · intro h r
    exact Complex.ofReal_injective (congrArg (fun a : ℝ →ᵇ ℂ => a r) h)
  · intro h
    ext r
    simp only [translated_apply, realSymbol_apply, h r]

theorem view_ne {t s r : ℝ} (hne : f (r+t) ≠ f (r+s)) :
    view t f hf hb ≠ view s f hf hb :=
  fun h => hne ((view_eq_iff _ _ _ _ _ _ _ _).mp h r)

theorem view_ne_meter {t r : ℝ} (hne : f (r+t) ≠ f r) :
    view t f hf hb ≠ meter f hf hb := by
  simpa [view] using view_ne f hf hb (t := t) (s := 0) (r := r) (by simpa using hne)

theorem view_joint : Continuous (fun p : ℝ × H => view p.1 f hf hb p.2) :=
  U_joint.comp ((continuous_fst.neg).prodMk ((meter f hf hb).continuous.comp U_joint))

theorem view_error_on {K : Set ℝ} {ψ : H} (hs : Supported K ψ) {t c ε : ℝ}
    (he : ∀ r ∈ K, |f (r+t) - c| ≤ ε) :
    ‖view t f hf hb ψ - (c : ℂ) • ψ‖ ≤ ε * ‖ψ‖ := by
  rw [view_multiplier]
  apply multiplier_error_on _ hs
  intro r hr
  rw [translated_apply, realSymbol_apply, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs]
  exact he r hr

#print axioms covariance
#print axioms meter_selfAdjoint
#print axioms view_eq_iff
#print axioms view_commute
#print axioms view_joint

end ADM.Slice.Shift
