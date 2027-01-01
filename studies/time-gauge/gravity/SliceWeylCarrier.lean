import SliceWeylCarrierFrame

/-! # A nonvanishing timelike response after recovering the spacelike commutator. -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Tidal
open WaveSharp (Momentum angle phase phase_neg phase_add phase_norm)
open Scalar (omega sincTime)
open Projector
open Smear (Profile)
open LocalAction.Torus (chord)
open scoped InnerProduct Real
variable {δ t : ℝ} {x y : X} {p : Profile δ} {k : Momentum} {F : Momentum → ℂ}
set_option maxHeartbeats 1400000
open Quantum.LatticeTT (turn pol)
open scoped ComplexConjugate
set_option maxRecDepth 3000
open Slot
open WaveSharp (angle_sub angle_neg angle_add)
variable {ε r : ℝ} {q : Profile ε} {u v : Slot}
open Quantum.HJ.Flow
open DeSitter (eta)
open Fock (Core embed six)
open Quantum.AntiWick.Infinite (neutral)
namespace Carrier

variable {K : Set (ℝ × ℝ)} {h b : ℝ}

theorem norm_uniform (p : Profile δ) (q : Profile ε) (c h : ℝ) (u v : Slot)
    (x y : X) (a : Core) (hK : IsCompact K) (hb : 0 < b) :
    ∀ᶠ R : ℕ in atTop, ∀ z ∈ K,
      |‖tetrad R p q c h u v x y a z‖ -
       ‖factor c h z * response p q c u v x y z‖ * ‖embed a‖| < b := by
  filter_upwards [uniform_tetrad p q c h u v x y a hK hb] with R hR z hz
  have h := lt_of_le_of_lt (abs_norm_sub_norm_le _ _) (hR z hz)
  rwa [norm_smul,six.identify_apply,LinearIsometry.norm_map] at h

theorem norm_limit (p : Profile δ) (q : Profile ε) (c h : ℝ) (u v : Slot)
    (x y : X) (a : Core) (z : ℝ × ℝ) :
    Tendsto (fun R => ‖tetrad R p q c h u v x y a z‖) atTop
       (𝓝 (‖factor c h z * response p q c u v x y z‖ * ‖embed a‖)) := by
  apply Metric.tendsto_nhds.mpr
  intro b hb
  filter_upwards [norm_uniform p q c h u v x y a (isCompact_singleton (x:=z)) hb]
    with R hR
  rw [Real.dist_eq]
  exact hR z (by simp)

theorem timelike (p : Profile δ) (q : Profile ε) (c : ℝ) (hh : 0 < h) (u : Slot)
    (x : X) (a : Core) (ha : ‖embed a‖ ≠ 0) (r : ℝ) :
    ∀ᶠ t : ℝ in 𝓝[≠] r, ∃ b : ℝ, 0 < b ∧
      ∀ᶠ R : ℕ in atTop, b < ‖tetrad R p q c h u u x x a (r,t)‖ := by
  have hη : Tendsto (fun t => eta c t - eta c r) (𝓝[≠] r) (𝓝[≠] 0) := by
    simpa only [sub_self] using ((DeSitter.eta_deriv c r).sub_const (eta c r)).tendsto_nhdsNE
      (one_div_ne_zero (size_pos c r).ne')
  filter_upwards [hη.eventually (kernel_near (p.combine q) u)] with t ht
  have hs : response p q c u u x x (r,t) ≠ 0 := by rw [response,sub_self]; exact ht
  have hf : factor c h (r,t) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mul_pos (scale_pos c hh r) (scale_pos c hh t)).ne'
  have hr := mul_pos (norm_pos_iff.mpr (mul_ne_zero hf hs)) (lt_of_le_of_ne (norm_nonneg _) ha.symm)
  obtain ⟨b,hb,hb'⟩ := exists_between hr
  exact ⟨b,hb,(norm_limit p q c h u u x x a (r,t)).eventually (lt_mem_nhds hb')⟩

#print axioms norm_uniform
#print axioms norm_limit
#print axioms timelike

end Carrier
end Tidal

end ADM.Slice
