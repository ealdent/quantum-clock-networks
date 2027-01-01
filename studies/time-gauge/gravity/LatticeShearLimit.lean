import LatticeShearJoint

/-! # Non-vanishing shear force for arbitrary shifts and rough parameter dependence -/
noncomputable section
namespace ADM.Quantum.LatticeShear
open TorusSpace Wheeler Filter
open LocalHessian (sine cosine phase sine_eval cosine_eval)
open LatticeTT (TT Lattice freqSq tensor mode)
open scoped Topology
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 680000
open LatticeLift LatticeReduced
open LatticeCharge (Site Data charge synth idx)
open scoped ContDiff
open LatticeChart
open EinsteinKinetic (MatJet)
variable {S : Finset Site} {c : ℝ} (u : LatticeChart.Chart S 0 c)


theorem weighted_mean {F N : ℝ → R} {A : R} (h : Joint F)
    (hN : Tendsto (fun t => avg ((N t - A)^2)) (𝓝[≠] (0:ℝ)) (𝓝 0)) :
    Tendsto (fun t => avg (N t * F t)) (𝓝[≠] (0:ℝ)) (𝓝 (avg (A * F 0))) := by
  have he := hN.mul (h.square.mean.mono_left nhdsWithin_le_nhds)
  rw [zero_mul] at he
  have hv := (squeeze_zero (fun t => sq_nonneg (avg ((N t-A) * F t)))
    (fun t => KernelTrace.cauchy (N t-A) (F t)) he).sqrt
  simp only [Real.sqrt_sq_eq_abs,Real.sqrt_zero] at hv
  have hu := (tendsto_zero_iff_abs_tendsto_zero (fun t => avg ((N t-A) * F t))).mpr hv
  have hA : Joint (fun _ => A) := Variation.fixed A
  have hw := hu.add ((hA.mul h).mean.mono_left nhdsWithin_le_nhds)
  simpa only [sub_mul,map_sub,sub_add_cancel,zero_add] using hw

theorem planar_limit {k : Lattice} {p : Coord S} (hk : k ≠ 0) (hp : Planar k p)
    (N : ℝ → R) (X : ℝ → Vec R) {A : R}
    (hN : Tendsto (fun t => avg ((N t - A)^2)) (𝓝[≠] (0:ℝ)) (𝓝 0)) :
    Tendsto (fun t => response u k p t (N t) (X t) / t^2) (𝓝[≠] (0:ℝ))
      (𝓝 (-avg (A * (pair (field p) (field p) + avg (pair (field p) (field p)) • (1:R))))) := by
  have e := (weighted_mean (integrand_joint u k p) hN).neg
  rw [integrand_zero u hp] at e
  refine e.congr' ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (small_ray u p)] with t ht he
  change t ≠ 0 at ht
  rw [response_eq u hk hp he]
  field_simp

theorem force_limit (i : ↥S) (b : Fin 2) (N : ℝ → R) (X : ℝ → Vec R) {a : ℝ}
    (hN : Tendsto (fun t => avg ((N t - a • (1:R))^2)) (𝓝[≠] (0:ℝ)) (𝓝 0)) :
    Tendsto (fun t => response u i.val.1.val (unitCoord i b) t (N t) (X t) / t^2)
      (𝓝[≠] (0:ℝ)) (𝓝 (-2*a)) := by
  have e := planar_limit u (TensorForm.forward_ne i.val.1.property) (unit_planar i b) N X hN
  rw [unit_norm,one_smul,smul_mul_assoc,one_mul,map_smul,smul_eq_mul,map_add,unit_norm,
    avg_one,show -(a*(1+1)) = -2*a by ring] at e
  exact e

theorem force_eventually (i : ↥S) (b : Fin 2) (N : ℝ → R) (X : ℝ → Vec R) {a : ℝ}
    (ha : a ≠ 0) (hN : Tendsto (fun t => avg ((N t - a • (1:R))^2)) (𝓝[≠] (0:ℝ)) (𝓝 0)) :
    ∀ᶠ t in 𝓝[≠] (0:ℝ), response u i.val.1.val (unitCoord i b) t (N t) (X t) ≠ 0 := by
  have h := (force_limit u i b N X hN).eventually
    (eventually_ne_nhds (mul_ne_zero (by norm_num : (-2:ℝ) ≠ 0) ha))
  exact h.mono fun t ht he => ht (by rw [he,zero_div])

#print axioms planar_limit
#print axioms force_limit
#print axioms force_eventually
end ADM.Quantum.LatticeShear
