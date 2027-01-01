import TorusQuadraticPointerBase

/-! # The same probes read the whole limiting trajectory -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Pointer
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
open LatticeCharge (Site)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open AntiWick.Infinite (End neutral vacuum vacuum_unit)
open Pair.Sample (signal)
open Sequence (origin)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
variable {a s c r t ε δ : ℝ} {u : Atlas s c} {A : Finset Site}
  {K : Set ↥neutral} {n : ℕ}


variable (w : Window u a)

include w in
/-- Exact transfer of the one-pair defect to the common finite band,
using consistency of the finite-mode star automorphisms. -/
theorem band_fits (n : ℕ) : Pair.Fits s c a (Pair.band n) n
    (fun t => physicalU s c (Pair.band n) 0 t vacuum) := by
  intro i hi t ht
  have h := Singular.down_defect w i n ht
  rw [agree_launch w (Singular.down_supported i n)
    ((Singular.down_supported i n).mono (Finset.singleton_subset_iff.mpr hi)) ht,
    transport_pull,pull_dist,map_smul,dist_eq_norm] at h
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  rw [← pow_mul,show (n+1)*2 = 2*n+2 by omega]
  exact le_add_of_nonneg_right (by positivity)

theorem read_apply (n : ℕ) (t : Reading a) :
    (dynamics w (origin w) t (read n)).val =
      transport s c (Pair.band n) 0 t.val (Pair.reader n) :=
  dynamics_apply w (origin w) t (read n) (supported n).1

theorem transport_error (s c : ℝ) (A : Finset Site) (t : ℝ) (P : End)
    (z : ℂ) (x : ↥neutral) :
    ‖transport s c A 0 t P x - z • x‖ =
    ‖P (physicalU s c A 0 t x) - z • physicalU s c A 0 t x‖ := by
  rw [transport_pull,pull_dist,map_smul,dist_eq_norm]

include w in
theorem band_vacuum :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, |t| ≤ a →
      ‖Pair.reader n (physicalU s c (Pair.band n) 0 t vacuum) -
        (signal t:ℂ) • physicalU s c (Pair.band n) 0 t vacuum‖ ^ 2 ≤ Pair.timeNoise s c n := by
  filter_upwards [Pair.precision u.branch s w.pos.le,eventually_gt_atTop 0] with n h hn t ht
  let ψ (τ : ℝ) := physicalU s c (Pair.band n) 0 τ vacuum
  have hψ : Pair.Precise s c a (Pair.band n) n ψ :=
    h (Pair.band n) (fun _ hi => (Pair.band_freq hi).1) ψ (band_fits w n)
  have hu : ‖ψ t‖ = 1 := ((physicalU s c (Pair.band n) 0 t).norm_map vacuum).trans vacuum_unit
  exact Pair.time_error (ψ:=ψ) hn u.branch hψ ht hu

/-- A quantitative vacuum estimate in the limiting algebra representation. -/
theorem vacuum_bound :
    ∀ᶠ n : ℕ in atTop, ∀ t : Reading a,
      ‖(dynamics w (origin w) t (read n)).val vacuum - (signal t.val:ℂ) • vacuum‖ ^ 2 ≤
        Pair.timeNoise s c n := by
  filter_upwards [band_vacuum w] with n h t
  rw [read_apply,transport_error]
  exact h t.val t.property

theorem signal_norm (t : Reading a) : ‖(signal t.val:ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real,Real.norm_eq_abs]
  refine (Pair.signal_size t.property).trans ?_
  rw [Real.tanh_eq_sinh_div_cosh,div_le_one (Real.cosh_pos _)]
  exact (Real.sinh_lt_cosh _).le

theorem norm_evolved (n : ℕ) (r t : Reading a) :
    ‖(dynamics w r t (read n)).val‖ ≤ 1 :=
  (dynamics_norm w r t (read n)).trans_le (norm_read n)

def deviation (n : ℕ) (t : Reading a) : End :=
  (dynamics w (origin w) t (read n)).val - (signal t.val:ℂ) • 1

theorem deviation_apply (n : ℕ) (t : Reading a) (x : ↥neutral) :
    deviation w n t x = (dynamics w (origin w) t (read n)).val x - (signal t.val:ℂ) • x := by
  rw [deviation,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.one_apply]

theorem deviation_norm (n : ℕ) (t : Reading a) : ‖deviation w n t‖ ≤ 2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num : (0:ℝ) ≤ 2)
  intro x
  rw [deviation_apply,two_mul]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · exact ((dynamics w (origin w) t (read n)).val.le_of_opNorm_le
      (norm_evolved w n _ t) x).trans_eq (one_mul _)
  rw [norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) (signal_norm t)

theorem read_point (x : ↥neutral) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ t : Reading a, ‖deviation w n t x‖ < ε := by
  obtain ⟨η,hη,hx⟩ := vacates.transfer x (half_pos he)
  filter_upwards [hx,vacuum_bound w,(Pair.timeNoise_zero s c).eventually
    (gt_mem_nhds (sq_pos_of_pos hη))] with n hn hv hδ t
  have hp : Supported (Pair.band n) (deviation w n t) :=
    Singular.shifted_supported (evolveOp_support w _ _ (read n) (supported n).1) _
  let F := (2:ℂ)⁻¹ • deviation w n t
  have hn' : ‖F‖ ≤ 1 := by
    refine F.opNorm_le_bound zero_le_one fun y => ?_
    unfold F
    rw [ContinuousLinearMap.smul_apply,norm_smul,norm_inv,Complex.norm_ofNat,
      inv_mul_le_iff₀ (by norm_num : (0:ℝ)<2),one_mul]
    exact (deviation w n t).le_of_opNorm_le (deviation_norm w n t) y
  have hv' : ‖deviation w n t vacuum‖ < η := by
    rw [deviation_apply]
    exact lt_of_pow_lt_pow_left₀ 2 hη.le ((hv t).trans_lt hδ)
  have hF := hn F (hp.scale _) hn'
  simp only [F,ContinuousLinearMap.smul_apply,norm_smul,norm_inv,Complex.norm_ofNat] at hF
  have ho := hF (by linarith only [hv',hη])
  linarith only [ho]

/-- A fixed self-adjoint contraction for each resolution. No frame,
Planck parameter or time enters the definition. -/
theorem read_uniform (hK : IsCompact K) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ x ∈ K, ∀ t : Reading a,
      ‖(dynamics w (origin w) t (read n)).val x - (signal t.val:ℂ) • x‖ < ε := by
  obtain ⟨R,_,hR,hcov⟩ := hK.finite_cover_balls (show 0 < ε/4 by positivity)
  have hf := (eventually_all_finite hR).mpr (fun x _ => read_point w x (half_pos he))
  filter_upwards [hf] with n hn x hx t
  obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (hcov hx)
  have hd := Metric.mem_ball.mp hxy
  rw [dist_eq_norm] at hd
  rw [← deviation_apply]
  refine (norm_le_norm_sub_add _ (deviation w n t y)).trans_lt ?_
  rw [← map_sub]
  exact (add_le_add ((deviation w n t).le_of_opNorm_le (deviation_norm w n t) (x-y))
    (hn y hy t).le).trans_lt (by linarith only [hd])

#print axioms band_fits
#print axioms vacuum_bound
#print axioms deviation_norm
#print axioms read_uniform
end ADM.Quantum.Osgood.Quadratic.Pointer
