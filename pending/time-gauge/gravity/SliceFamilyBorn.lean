import SliceFamilyClock

/-! # Exact drift of a fixed finite-width state in the untranslated Einstein patch -/
noncomputable section
namespace ADM.Slice.Family
open Filter Set
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3300
set_option maxHeartbeats 1300000
open Quantum.TorusAtlas (Atlas Gauge)
open Quantum.Motion (Launch)
open Signal (segment ruler mix rate)
open Pair Shift
open scoped BoundedContinuousFunction

variable {s c a T ε p t r : ℝ} {u : Atlas s c} {j : Fin 5} {γ : ℝ → Quantum.TorusAtlas.State}
variable (q : Launch u a j p T ε γ) (b : Gauge u)

open MeasureTheory
open scoped InnerProductSpace

theorem expectation_bound (f : ℝ → ℝ) (hf : Continuous f)
    (hb : ∃ C : ℝ, ∀ r, |f r| ≤ C) {K : Set ℝ} {ψ : H} (hψ : Supported K ψ)
    {L : ℝ} (hl : ∀ η ∈ K, L ≤ f (η+t) - f (η+r)) :
    L * ‖ψ‖^2 ≤ (⟪ψ, Shift.view t f hf hb ψ⟫_ℂ).re - (⟪ψ, Shift.view r f hf hb ψ⟫_ℂ).re := by
  let Y v := Shift.view v f hf hb ψ
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]
  change L * RCLike.re ⟪ψ,ψ⟫_ℂ ≤ RCLike.re ⟪ψ,Y t⟫_ℂ - RCLike.re ⟪ψ,Y r⟫_ℂ
  have hi (z : H) := (L2.integrable_inner (𝕜:=ℂ) ψ z).re
  rw [L2.inner_def,L2.inner_def,L2.inner_def,← integral_re (L2.integrable_inner (𝕜:=ℂ) ψ ψ),
    ← integral_re (L2.integrable_inner (𝕜:=ℂ) ψ (Y t)),
    ← integral_re (L2.integrable_inner (𝕜:=ℂ) ψ (Y r)),← integral_const_mul,
    ← integral_sub (hi (Y t)) (hi (Y r))]
  refine integral_mono_ae ((hi ψ).const_mul L) ((hi (Y t)).sub (hi (Y r))) ?_
  filter_upwards [hψ,view_ae t f hf hb ψ,view_ae r f hf hb ψ] with η hη ht hr
  have he (v : ℝ) (hv : Y v η = (f (η+v) : ℂ) * ψ η) :
      RCLike.re ⟪ψ η, Y v η⟫_ℂ = f (η+v) * RCLike.re ⟪ψ η, ψ η⟫_ℂ := by
    rw [hv,← smul_eq_mul,inner_smul_right]
    exact Complex.re_ofReal_mul _ _
  rw [he t ht,he r hr,← sub_mul,inner_self_eq_norm_sq]
  by_cases hk : η ∈ K
  · exact mul_le_mul_of_nonneg_right (hl η hk) (sq_nonneg _)
  simp [hη hk]

def center (T : ℝ) : Set ℝ := Icc (-(T/8)) (T/8)

private theorem offset {η : ℝ} (hη : η ∈ center T) (ht : |t| ≤ T/4) (hT : 0 < T) :
    |η+t| < T/2 :=
  (abs_add_le η t).trans_lt (by linarith only [abs_le.mpr hη,ht,hT])

theorem center_einstein {η : ℝ} (hη : η ∈ center T) (ht : |t| ≤ T/4)
    (x : X) (v w : V) :
    let f := commonFrame b (segment q) q.duration (parameter q.duration η)
    (f.g =ᶠ[𝓝 ((t,x) : V)] fun z => (Einstein.segmentFrame b (segment q)).g (z.1+η,z.2)) ∧
    Quantum.TorusAtlas.Spacetime.Geometry.ricci b γ (t+η) x v w =
      (3*c^2/16) * f.g (t,x) v w := by
  have he : (parameter q.duration η).val = η :=
    Fiber.clipped_eq ((abs_le.mpr hη).trans (show T/8 ≤ 2*T by linarith [q.duration]))
  have hv : |t+(parameter q.duration η).val| < T/2 := by
    rw [he,add_comm]; exact offset hη ht q.duration
  have h₁ := common_g_germ b (segment q) q.duration (parameter q.duration η) (p := (t,x)) hv
  have h₂ := common_ricci b (segment q) q.duration (Signal.charge q)
    (parameter q.duration η) (t,x) v w
  rw [he] at h₁
  rw [cut_eq q.duration hv.le, he] at h₂
  exact ⟨h₁,h₂⟩

theorem center_rate {ψ : H} (hn : ‖ψ‖ = 1) (hψ : Supported (center T) ψ)
    (hr : |r| ≤ T/4) (ht : |t| ≤ T/4) (hrt : r ≤ t) :
    rate u a T j p * (t-r) ≤ (⟪ψ, clock q b t ψ⟫_ℂ).re - (⟪ψ, clock q b r ψ⟫_ℂ).re := by
  have hl (η : ℝ) (hη : η ∈ center T) :
      rate u a T j p * (t-r) ≤ clockSymbol u a T γ j (η+t) - clockSymbol u a T γ j (η+r) := by
    have h := clock_rate q b (offset hη hr q.duration).le (offset hη ht q.duration).le
      (add_le_add_left hrt η)
    simpa only [add_sub_add_left_eq_sub] using h
  simpa only [hn,one_pow,mul_one] using
    expectation_bound _ (clock_cont q b) (clock_bound q b) hψ hl

theorem center_packet (hT : 0 < T) : ∀ᶠ n : ℕ in atTop, Supported (center T) (packet n) := by
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually
    (gt_mem_nhds (show 0 < T/8 by positivity))] with n hn
  filter_upwards [packet_supported n] with η hη he
  exact hη fun h => he ⟨(show -(T/8) ≤ 0 by linarith).trans h.1,h.2.trans hn.le⟩

#print axioms expectation_bound
#print axioms center_einstein
#print axioms center_rate
#print axioms center_packet

end ADM.Slice.Family
