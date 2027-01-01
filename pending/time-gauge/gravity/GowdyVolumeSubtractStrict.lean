import GowdyVolumeSubtractStill
import GowdyVolumeFlowTail

/-! # Strict clock ordering for every nonzero packet

For an orbit in the reciprocal domain, stationarity of all half-line
probabilities makes the cumulative mass of the reciprocal packet
constant in the threshold. The two tails then force it to vanish.
A time average extends strict separation to the entire Hilbert space.
-/
noncomputable section
namespace ADM.Gowdy.VolumeSubtract
open History Filter Set MeasureTheory
open ADM.Quantum.TorusUnitary
open VolumeProp VolumeFlow
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1000000
set_option maxRecDepth 2800

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

open ArealFourier (fourier)

omit [CompleteSpace E] in
private theorem lift_one (x : Kin E) : Lift (1 : E →L[ℂ] E) x = x := by
  apply Lp.ext
  exact lift_ae (1 : E →L[ℂ] E) x

private theorem shift_mass (x : Kin E) (c h : ℝ) :
    weight (1 : E →L[ℂ] E) c (shift h (fourier x)) = mass (c-h) x := by
  rw [weight,lift_one,left_shift,LinearIsometryEquiv.inner_map_map]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) _

private theorem still_rate {z y : Kin E} (hz : TimesK z y) (s c : ℝ)
    (he : ∀ᶠ t in 𝓝 s, mass c (run t y) = mass c y) :
    HasDerivAt (fun r => mass r (run s z)) 0 c := by
  let B := scalar E
  have ht : HasDerivAt (fun b => run b y) ((-Complex.I) •
      (Lift (B.P s) (run s y) + Lift (B.C s) (run s z))) s :=
    dynamics_derivative B 0 s hz
  have hw : HasDerivAt (fun h => shift h (fourier (run s z))) (Complex.I • fourier (run s y)) 0 :=
    VolumeShift.derivative (domain_preserved B 0 s hz)
  have h₁ : deriv (fun t => mass c (run t y)) s = 0 :=
    ((hasDerivAt_const s (mass c y)).congr_of_eventuallyEq he).deriv
  have h₂ : deriv (fun t => mass c (run t y)) s =
      deriv (fun h => weight (B.C s) c (shift h (fourier (run s z)))) 0 :=
    VolumeFlow.flux (B.P_sa s) (B.C_sa s) (fourier_rate ht) hw c
  have h₃ := weight_rate (B.C_sa s) hw c
  have hd : HasDerivAt (fun h => weight (1 : E →L[ℂ] E) c
      (shift h (fourier (run s z)))) 0 0 := h₃.congr_deriv (h₃.deriv.symm.trans
        (h₂.symm.trans h₁))
  simp_rw [shift_mass] at hd
  have hc := (hasDerivAt_id' c).const_sub c
  have hf := (show HasDerivAt (fun h => mass (c-h) (run s z)) 0 (c-c) by simpa using hd).comp c hc
  simpa only [Function.comp_def,sub_sub_cancel,mul_zero,zero_mul] using hf

theorem mass_constant {x : Kin E} (he : ∀ c : ℝ, HasDerivAt (fun r => mass r x) 0 c) :
    x = 0 := by
  have hc : ∀ u v, mass u x = mass v x := fun u v =>
    isOpen_univ.is_const_of_deriv_eq_zero convex_univ.isPreconnected
      (fun t _ => (he t).differentiableAt.differentiableWithinAt)
      (fun t _ => (he t).deriv) (mem_univ u) (mem_univ v)
  have hl : Tendsto (fun t : ℝ => mass (0 - 3/4*t) x) atTop (𝓝 0) := by
    simpa only [mass,zero_pow (by decide : 2 ≠ 0)] using (left_tail 0 (fourier x)).pow 2
  have h₀ (c : ℝ) : mass c x = 0 :=
    tendsto_nhds_unique tendsto_const_nhds (hl.congr' (Eventually.of_forall fun t => hc _ c))
  have hr := (right_tail 0 (fourier x)).pow 2
  have hk : Tendsto (fun _ : ℝ => ‖x‖^2) atTop (𝓝 ((0:ℝ)^2)) := by
    refine hr.congr' (Eventually.of_forall fun t => ?_)
    have hh := partition (0+3/4*t) (fourier x)
    have hm : ‖left (0+3/4*t) (fourier x)‖^2 = 0 := h₀ _
    rwa [hm,zero_add,LinearIsometryEquiv.norm_map] at hh
  simpa using (tendsto_nhds_unique tendsto_const_nhds hk : ‖x‖^2 = (0:ℝ)^2)

theorem run_strict {t : ℝ} (ht : 0 < t) {x : Kin E} (hx : x ≠ 0) :
    ∃ c, mass c (run t x) < mass c x := by
  by_contra! h
  let s := t/2
  let r := s/2
  have hs : 0 < s := by unfold s; positivity
  have hr : r ∈ Ioo 0 s := ⟨half_pos hs,half_lt_self hs⟩
  have he (c : ℝ) : mass c (run (s+s) x) = mass c x := by
    rw [show s+s = t by unfold s; ring]
    exact le_antisymm (mass_le ht.le c x) (h c)
  let z := Complex.I • (run s x - x)
  have hz : run r z = 0 := by
    refine mass_constant fun c => still_rate (slab_domain s x) r c ?_
    filter_upwards [isOpen_Ioo.mem_nhds hr] with b hb
    exact slab_still hs c x (he c) b (Ioo_subset_Icc_self hb)
  have hw : z = 0 := (run r).injective (hz.trans (map_zero _).symm)
  have hy : run s x = x := sub_eq_zero.mp
    ((smul_eq_zero.mp hw).resolve_left Complex.I_ne_zero)
  exact run_separates hs.ne' hx 1 (hy.trans (one_smul ℂ x).symm)

variable {A : Model E} (d : Cut A)

/-- Removing a positive integrated scalar increases the cumulative
probability at some threshold, for every nonzero input. -/
theorem Cut.strict {a b : ℝ} (h : 0 < d.action a b) {x : Kin E} (hx : x ≠ 0) :
    ∃ c, mass c ((history A).U a b x) < mass c ((history d.model).U a b x) := by
  rw [← d.restore]
  apply run_strict h
  rw [← norm_ne_zero_iff,LinearIsometryEquiv.norm_map,norm_ne_zero_iff]
  exact hx

#print axioms mass_constant
#print axioms run_strict
#print axioms Cut.strict

end ADM.Gowdy.VolumeSubtract
