import SplitRecoveryPulseWindow

/-! # Weak convergence with no loss of norm is already impossible -/
noncomputable section
namespace ADM.SplitWick.Recovery
open Grid Filter Topology Set MeasureTheory
open scoped InnerProductSpace
set_option maxHeartbeats 850000
variable {β κ : Type} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {J : Poly β κ → H} {A : ℕ → Op β κ} {V : ℝ} {B : Wave.Form β κ}
  {s : ℕ → ℝ} {z : ℕ → ℂ} {ψ : ℕ → ℝ → H} {C : ℝ}

/-- A single real overlap reaching the full norm suffices. -/
theorem strong_of_overlap {x : ℕ → H} {v : H}
    (hn : ∀ j, ‖x j‖ = ‖v‖)
    (hl : Tendsto (fun j => (⟪v,x j⟫_ℂ).re) atTop (𝓝 (‖v‖^2))) :
    Tendsto x atTop (𝓝 v) := by
  have hh : Tendsto (fun j => ‖v - x j‖^2) atTop (𝓝 0) := by
    have hm := ((hl.const_mul 2).const_sub (‖v‖^2)).add_const (‖v‖^2)
    rw [show ‖v‖^2 - 2 * ‖v‖^2 + ‖v‖^2 = 0 by ring] at hm
    refine hm.congr' ?_
    filter_upwards with j
    rw [norm_sub_sq (𝕜:=ℂ),hn]
    rfl
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have he (j : ℕ) : ‖v - x j‖ = ‖x j - v‖ := norm_sub_rev _ _
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero,he] using hh.sqrt

variable [CompleteSpace H] {a b : ℝ} {L : ℝ → H}
theorem Pulse.no_weak_orbit (hp : Pulse J A z ψ) (hJ : Realizes J)
    (ha : Wave.Converges A B) (h : Moments (rescale s A) V)
    (hs : Tendsto s atTop atTop) (hc : ∀ j t, ‖ψ j t‖ ≤ C)
    (hn : ∀ j t, t ∈ Ioo a b → ‖ψ j t‖ = ‖L t‖)
    (hne : ∃ t ∈ Ioo a b, L t ≠ 0) (hL : ContinuousOn L (Ioo a b)) :
    ¬ (∀ᵐ t : ℝ, t ∈ Ioo a b → ∀ w : H,
      Tendsto (fun j => ⟪w,ψ j t⟫_ℂ) atTop (𝓝 ⟪w,L t⟫_ℂ)) := by
  intro hl
  obtain ⟨t,ht,hnz⟩ := hne
  apply hnz
  apply hp.vanishes hJ ha h hs hc _ hL t ht
  filter_upwards [hl] with r hr hr'
  apply strong_of_overlap (fun j => hn j r hr')
  rw [←show (⟪L r,L r⟫_ℂ).re = ‖L r‖^2 from inner_self_eq_norm_sq (𝕜:=ℂ) _]
  exact (Complex.continuous_re.tendsto _).comp (hr hr' _)

#print axioms strong_of_overlap
#print axioms Pulse.no_weak_orbit
end ADM.SplitWick.Recovery
