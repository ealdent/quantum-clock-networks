import TorusCanonicalSingularVacuum

/-! A quantitative strong estimate on every neutral vector, uniform in
time, calibration choice and finite supersets of the remote sites. -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Escape
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Classical
open LatticeCharge (Site)
open AntiWick (basis basis_left)
open AntiWick.Infinite (AllMode AllOcc Space neutral End)
open AntiWick.Infinite.Occupation (ParticleCap fock_mass)
open Pair (gain waveAngle)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1200000

open Singular (clear quiet vacancy Vacates)
open Pair (left right wedge)
variable {s c t : ℝ} {A S : Finset Site} {i : Site} {μ : AllOcc}
  {x y : Space} {U : Motion} {n : ℕ}

open AntiWick.Infinite (vacuum vacuum_unit)
variable {v : ↥neutral}

def error (s c : ℝ) (v : ↥neutral) (n : ℕ) :=
  ‖v - clear (wedge n) v‖ + Real.sqrt (decay s c n) * ‖v‖

theorem error_zero (s c : ℝ) (v : ↥neutral) : Tendsto (error s c v) atTop (𝓝 0) := by
  have ht := (tendsto_const_nhds (x:=v)).sub (wedge_vacates.strong v)
  simpa only [sub_self,norm_zero,Real.sqrt_zero,zero_mul,zero_add] using
    ht.norm.add ((decay_zero s c).sqrt.mul_const ‖v‖)

theorem estimate (hc : c ≠ 0) (h : Calibrated s c A t U)
    (hs : wedge n ⊆ A) (v : ↥neutral) :
    ‖observe h.good.restrict (clear (wedge n)) v‖ ≤ error s c v n := by
  let P := clear (wedge n)
  let W := h.good.restrict
  have hq (i : Site) (hi : i ∈ wedge n) (μ : AllOcc) (hm : left i ∈ μ) :
      (P v).val μ = 0 := by
    have hμ : μ ∉ quiet (wedge n) := fun hμ => hμ i hi true hm
    exact if_neg hμ
  rw [observe_apply,LinearIsometryEquiv.norm_map]
  refine (norm_le_norm_sub_add _ (P (W (P v)))).trans (add_le_add ?_ ?_)
  · change ‖P (W v) - P (W (P v))‖ ≤ _
    rw [←map_sub,←map_sub]
    exact (Pair.Escape.project_le _ _).trans_eq (W.norm_map _)
  exact (quiet_bound hc h hs hq).trans
    (mul_le_mul_of_nonneg_left (Pair.Escape.project_le _ _) (Real.sqrt_nonneg _))

theorem uniform (s : ℝ) (hc : c ≠ 0) (v : ↥neutral) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (t : ℝ) (A : Finset Site) (U : Motion),
      ∀ h : Calibrated s c A t U, wedge n ⊆ A →
        ‖observe h.good.restrict (clear (wedge n)) v‖ < ε := by
  filter_upwards [(error_zero s c v).eventually (gt_mem_nhds he)] with n hn t A U h hs
  exact (estimate hc h hs v).trans_lt hn

theorem strong (hc : c ≠ 0) {τ : ℕ → ℝ} {B : ℕ → Finset Site} {V : ℕ → Motion}
    (h : ∀ n, Calibrated s c (B n) (τ n) (V n)) (hs : ∀ᶠ n in atTop, wedge n ⊆ B n)
    (v : ↥neutral) :
    Tendsto (fun n => observe (h n).good.restrict (clear (wedge n)) v) atTop (𝓝 0) := by
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  simp only [sub_zero]
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (hs.mono fun n hn => estimate hc (h n) hn v) (error_zero s c v)

/-- Even allowing arbitrary phases, the calibrated vectors escape every
fixed Fock test vector weakly on the entire net of finite active sets. -/
theorem weak_escape (hc : c ≠ 0) (s : ℝ) (v w : ↥neutral) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ A : Finset Site in atTop, ∀ (t : ℝ) (U : Motion),
      ∀ h : Calibrated s c A t U, ‖⟪w,h.good.restrict v⟫_ℂ‖ < ε := by
  have hw := (tendsto_const_nhds (x:=w)).sub (wedge_vacates.strong w)
  have ht : Tendsto (fun n => ‖w - clear (wedge n) w‖ * ‖v‖ + ‖w‖ * error s c v n)
      atTop (𝓝 0) := by
    simpa using (hw.norm.mul_const ‖v‖).add ((error_zero s c v).const_mul ‖w‖)
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds he)).exists
  filter_upwards [eventually_ge_atTop (wedge n)] with A hA t U h
  let W := h.good.restrict
  have hr := estimate hc h hA v
  rw [observe_apply,LinearIsometryEquiv.norm_map] at hr
  have heq : ⟪w,W v⟫_ℂ =
      ⟪w - clear (wedge n) w,W v⟫_ℂ + ⟪w,clear (wedge n) (W v)⟫_ℂ := by
    rw [inner_sub_left,clear,Pair.Escape.project_inner,sub_add_cancel]
  change ‖⟪w,W v⟫_ℂ‖ < ε
  rw [heq]
  refine (norm_add_le _ _).trans_lt (lt_of_le_of_lt (add_le_add ?_ ?_) hn)
  · simpa only [W.norm_map] using norm_inner_le_norm (𝕜:=ℂ) (w-clear (wedge n) w) (W v)
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hr (norm_nonneg _))

#print axioms estimate
#print axioms uniform
#print axioms strong
#print axioms weak_escape

end ADM.Quantum.Osgood.Quadratic.Canonical.Escape
