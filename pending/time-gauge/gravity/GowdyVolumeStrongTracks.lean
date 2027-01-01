import GowdyVolumeStrongBound

/-! # A locally uniform criterion for tracking by every fixed scalar packet -/
noncomputable section
namespace ADM.Gowdy.VolumeStrong
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Set VolumeProp VolumePhase VolumeChannel
open Weyl (phase)
open scoped InnerProductSpace
variable {E : ℕ → Type} [∀ n, NormedAddCommGroup (E n)]
  [∀ n, InnerProductSpace ℂ (E n)] [∀ n, CompleteSpace (E n)]
variable {A : ∀ n, Model (E n)} {v : ∀ n, E n} {s : ℕ → ℝ} {d : ℝ → ℝ} {I : Set ℝ}

def Concentrates (A : ∀ n, Model (E n)) (v : ∀ n, E n) (s : ℕ → ℝ) : Prop :=
  ∀ h : ℝ, ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
    ∀ᶠ n in atTop, 0 ≤ ε n ∧ ∀ r, |r| ≤ h → residual (A n) (v n) (s n) r ≤ ε n

theorem tracks (hv : ∀ n, ‖v n‖ = 1) (hs : Tendsto s atTop atTop)
    (he : Concentrates A v s) (hd : Continuous d)
    (hu : TendstoLocallyUniformly (fun n => action (A n) (v n) (s n)) d atTop)
    (hi : IsCompact I) : TracksOn A v s d I := by
  obtain ⟨H,hH⟩ := hi.exists_bound_of_continuousOn hd.continuousOn
  obtain ⟨h,hh⟩ := hi.exists_bound_of_continuousOn (continuous_id (X := ℝ)).continuousOn
  obtain ⟨ε,hε,hz⟩ := he h
  intro t ht p
  have hD : Tendsto (fun n => |action (A n) (v n) (s n) (t n) - d (t n)|) atTop (𝓝 0) := by
    have hc := tendstoLocallyUniformly_iff_forall_isCompact.mp hu I hi
    refine Metric.tendsto_nhds.mpr fun e he' => ?_
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hc e he'] with n hn
    simpa only [Real.dist_eq,sub_zero,abs_abs,abs_sub_comm] using hn (t n) (ht n)
  have hc := (hε.const_mul (2*|p| * h)).add ((hD.const_mul (2*|p|)).add
    ((tendsto_const_nhds (x := 2*|p|^2)).div_atTop hs |>.mul_const H))
  simp only [mul_zero,zero_mul,zero_add] at hc
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hc
  filter_upwards [hz,hs.eventually (eventually_gt_atTop 0),
    hs.eventually (eventually_ge_atTop (-2*p))] with n hn hn' hp
  have hb : |t n| ≤ h := by simpa only [id_eq,Real.norm_eq_abs] using hh (t n) (ht n)
  refine bound (A n) (v n) hn' (by linarith) (hv n) hb hn.1 ?_ le_rfl ?_
  · intro r hr
    have ht' := abs_le.mp hb
    have h₀ := (abs_nonneg _).trans hb
    exact hn.2 r (abs_le.mpr ⟨(le_min (neg_nonpos.mpr h₀) ht'.1).trans hr.1,
      hr.2.trans (max_le h₀ ht'.2)⟩)
  · simpa only [Real.norm_eq_abs,Function.comp_apply] using hH (t n) (ht n)

#print axioms Concentrates
#print axioms tracks

end ADM.Gowdy.VolumeStrong
