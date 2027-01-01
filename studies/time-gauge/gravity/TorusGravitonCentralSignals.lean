import TorusGravitonCentralCross
import TorusGravitonBias

/-! # Separation by elapsed scale and by signed launch rate -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair.Central
open LatticeCharge (Site)
open AntiWick.Infinite (End neutral Space AllMode AllOcc)
open Sample (Hilbert)
open Filter
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {S T : Finset Site} {A B : End} {i : Site} {m n : ℕ}


variable {ι : Type} {l : Filter ι} {x y : ι → Hilbert} {N : ι → ℕ}
  {s c s' d t u : ℝ}

/-- Incoherence means vanishing cross amplitudes against every fixed test
in the operator-norm closure of the finite-support commutant class. -/
def Incoherent (l : Filter ι) (x y : ι → Hilbert) : Prop :=
  ∀ A, QuasiLocal A → Tendsto (fun j => ⟪x j,A (y j)⟫_ℂ) l (𝓝 0)

theorem Incoherent.overlap (h : Incoherent l x y) :
    Tendsto (fun j => ⟪x j,y j⟫_ℂ) l (𝓝 0) := by
  simpa only [ContinuousLinearMap.one_apply] using h 1 Local.one.quasi

theorem Incoherent.symm (h : Incoherent l x y) : Incoherent l y x := by
  intro A ha
  have he := (h _ ha.adjoint).star
  simpa only [star_zero,ContinuousLinearMap.adjoint_inner_right,
    Complex.star_def,inner_conj_symm] using he

theorem time_off (hN : Tendsto N l atTop)
    (hx : ∀ᶠ j in l, ‖x j‖ = 1) (hy : ∀ᶠ j in l, ‖y j‖ = 1) (htu : t ≠ u)
    (hr : Tendsto (fun j => ‖reader (N j) (x j) - (Sample.signal t:ℂ) • x j‖) l (𝓝 0))
    (hs : Tendsto (fun j => ‖reader (N j) (y j) - (Sample.signal u:ℂ) • y j‖) l (𝓝 0)) :
    Incoherent l x y := by
  have hd : 0 < |Sample.signal t - Sample.signal u| :=
    abs_pos.mpr (sub_ne_zero.mpr (Sample.signal_anti.injective.ne htu))
  intro A ha
  exact off (D:=fun j => reader (N j)) (a:=fun _ => Sample.signal t)
    (b:=fun _ => Sample.signal u) ha (fun _ => reader_sa _)
    (fun _ hb => hN.eventually (hb.meters.mono fun _ h => h.1)) hx hy hd
    (Eventually.of_forall fun _ => le_rfl) hr hs

theorem drift_ne (ht : t ≠ 0) (hrate : launchRate s c ≠ launchRate s' d) :
    drift s c t ≠ drift s' d t := by
  have he : 1 - Real.exp t ≠ 0 := sub_ne_zero.mpr fun h =>
    ht (Real.exp_injective (h.symm.trans Real.exp_zero.symm))
  intro h
  rw [drift,drift,div_left_inj' (by positivity),mul_left_inj' he] at h
  exact hrate h

/-- At any fixed nonzero time, signed rates separated macroscopically give
a persistent gap between the calibrated finite phase readings. -/
theorem rate_gap (hc : c ≠ 0) (hd : d ≠ 0) (ht : t ≠ 0)
    (hrate : launchRate s c ≠ launchRate s' d) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop,
      δ ≤ |phaseSignal s c n t - phaseSignal s' d n t| := by
  let D := 1 - Real.exp (-t)
  have hD : 0 < |D| := abs_pos.mpr (sub_ne_zero.mpr fun he =>
    ht (neg_eq_zero.mp (Real.exp_injective (he.symm.trans Real.exp_zero.symm))))
  let g := |drift s c t - drift s' d t|
  have hg : 0 < g := abs_pos.mpr (sub_ne_zero.mpr (drift_ne ht hrate))
  have he : 0 < g/4 := by positivity
  refine ⟨g/2/|D|,by positivity,?_⟩
  filter_upwards [drift_uniform s hc |t| he,drift_uniform s' hd |t| he] with n h h'
  have h₁ : |drift s c t - D * phaseSignal s c n t| < g/4 := by
    rw [abs_sub_comm]
    exact h t le_rfl
  have h₂ : |D * phaseSignal s' d n t - drift s' d t| < g/4 := h' t le_rfl
  rw [div_le_iff₀ hD,mul_comm,← abs_mul,mul_sub]
  have hb : g ≤ |drift s c t - D * phaseSignal s c n t| +
      (|D * phaseSignal s c n t - D * phaseSignal s' d n t| +
        |D * phaseSignal s' d n t - drift s' d t|) :=
    (abs_sub_le _ _ _).trans (add_le_add le_rfl (abs_sub_le _ _ _))
  linarith only [hb,h₁,h₂]

private theorem amplified_sa (n : ℕ) :
    IsSelfAdjoint ((amplifier n:ℂ) • phaseMeter n) := by
  have h := phaseMeter_sa n
  unfold IsSelfAdjoint at h ⊢
  rw [ContinuousLinearMap.star_eq_adjoint] at h ⊢
  rw [map_smulₛₗ,Complex.conj_ofReal,h]

theorem rate_off (hN : Tendsto N l atTop)
    (hx : ∀ᶠ j in l, ‖x j‖ = 1) (hy : ∀ᶠ j in l, ‖y j‖ = 1)
    (hc : c ≠ 0) (hd : d ≠ 0) (ht : t ≠ 0)
    (hrate : launchRate s c ≠ launchRate s' d)
    (hr : Tendsto (fun j => ‖(amplifier (N j):ℂ) • phaseMeter (N j) (x j) -
      (phaseSignal s c (N j) t:ℂ) • x j‖) l (𝓝 0))
    (hs : Tendsto (fun j => ‖(amplifier (N j):ℂ) • phaseMeter (N j) (y j) -
      (phaseSignal s' d (N j) t:ℂ) • y j‖) l (𝓝 0)) :
    Incoherent l x y := by
  obtain ⟨δ,hδ,hg⟩ := rate_gap hc hd ht hrate
  intro A ha
  exact off (D:=fun j => (amplifier (N j):ℂ) • phaseMeter (N j))
    (a:=fun j => phaseSignal s c (N j) t) (b:=fun j => phaseSignal s' d (N j) t)
    ha (fun _ => amplified_sa _) (fun _ hb =>
      hN.eventually (hb.meters.mono fun n h => scale_comm h.2 (amplifier n : ℂ)))
    hx hy hδ (hN.eventually hg) hr hs

#print axioms Incoherent.overlap
#print axioms Incoherent.symm
#print axioms time_off
#print axioms rate_gap
#print axioms rate_off

end ADM.Quantum.Osgood.Pair.Central
