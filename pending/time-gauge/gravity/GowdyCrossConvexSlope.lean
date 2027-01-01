import GowdyCrossConvexVolume
import Mathlib.Analysis.Convex.Deriv

/-! # Convexity and rigidity of the mean logarithmic volume

Zero second derivative at a single instant only constrains the spatial
profiles on that slice. Equal slopes at two distinct times force global
spatial homogeneity, since the intermediate slices determine the velocities.
-/
noncomputable section
namespace ADM.Gowdy.Cross.Convex
open Real Canonical Set Filter
open scoped Topology
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000

variable {φ ψ γ : Field} {L a b : ℝ}
variable (hL : 0 < L) (hφ : Smooth2 φ) (hψ : Smooth2 ψ) (hγ : Smooth2 γ)
    (he : Equations φ ψ γ) (hf : Periodic φ) (hh : Periodic ψ)

include hL hφ hγ he in
theorem logVolume_diff : Differentiable ℝ (logVolume L φ ψ γ) :=
  fun τ => (logVolume_rate hL hφ hγ he τ).differentiableAt

include hL hφ hψ hγ he hf hh

theorem slope_diff : Differentiable ℝ (deriv (logVolume L φ ψ γ)) :=
  fun τ => (logVolume_acceleration hL hφ hψ hγ he hf hh τ).differentiableAt

theorem acceleration_zero_iff (τ : ℝ) :
    deriv (deriv (logVolume L φ ψ γ)) τ = 0 ↔
      UniformAt φ (exp τ) ∧ UniformAt ψ (exp τ) := by
  rw [(logVolume_acceleration hL hφ hψ hγ he hf hh τ).deriv,div_eq_zero_iff,
    or_iff_left (by positivity),mul_eq_zero,or_iff_right (by positivity),
    spatialPower_zero_iff hφ hψ hf hh (exp_pos τ)]

theorem acceleration_nonneg (τ : ℝ) : 0 ≤ deriv (deriv (logVolume L φ ψ γ)) τ := by
  rw [(logVolume_acceleration hL hφ hψ hγ he hf hh τ).deriv]
  exact div_nonneg (mul_nonneg (sq_nonneg _) (intervalIntegral.integral_nonneg
    (by positivity) (fun x _ => spatialPower_nonneg φ ψ (p := (exp τ,x)) (exp_pos τ))))
    (by positivity)

theorem slope_mono : Monotone (deriv (logVolume L φ ψ γ)) :=
  monotone_of_deriv_nonneg (slope_diff hL hφ hψ hγ he hf hh)
    (acceleration_nonneg hL hφ hψ hγ he hf hh)

theorem convex : ConvexOn ℝ univ (logVolume L φ ψ γ) :=
  Monotone.convexOn_univ_of_deriv (logVolume_diff hL hφ hγ he)
    (slope_mono hL hφ hψ hγ he hf hh)

theorem slope_constant (hu : Homogeneous φ ψ) (a b : ℝ) :
    deriv (logVolume L φ ψ γ) a = deriv (logVolume L φ ψ γ) b :=
  is_const_of_deriv_eq_zero (slope_diff hL hφ hψ hγ he hf hh)
    (fun τ => (acceleration_zero_iff hL hφ hψ hγ he hf hh τ).mpr (hu _ (exp_pos τ))) a b

theorem slope_eq_iff (hab : a < b) :
    deriv (logVolume L φ ψ γ) a = deriv (logVolume L φ ψ γ) b ↔ Homogeneous φ ψ := by
  refine ⟨?_,fun hu => slope_constant hL hφ hψ hγ he hf hh hu a b⟩
  intro hz
  have hm := slope_mono hL hφ hψ hγ he hf hh
  have hi (τ : ℝ) (hτ : τ ∈ Ioo a b) : UniformAt φ (exp τ) ∧ UniformAt ψ (exp τ) := by
    have hconst : deriv (logVolume L φ ψ γ) =ᶠ[𝓝 τ] fun _ => deriv (logVolume L φ ψ γ) a := by
      filter_upwards [Ioo_mem_nhds hτ.1 hτ.2] with y hy
      exact le_antisymm ((hm hy.2.le).trans_eq hz.symm) (hm hy.1.le)
    apply (acceleration_zero_iff hL hφ hψ hγ he hf hh τ).mp
    rw [hconst.deriv_eq]
    exact (hasDerivAt_const τ _).deriv
  obtain ⟨c,hac,hcb⟩ := exists_between hab
  have hw : Waves φ ψ := fun p hp => ⟨(he p hp).1,(he p hp).2.1⟩
  refine homogeneous_of_neighborhood hφ hψ hw hf hh (exp_pos c) ?_
  filter_upwards [Ioo_mem_nhds (exp_strictMono hac) (exp_strictMono hcb)] with u hu
  have hu₀ := (exp_pos a).trans hu.1
  have h₁ := log_lt_log (exp_pos a) hu.1
  have h₂ := log_lt_log hu₀ hu.2
  rw [log_exp] at h₁ h₂
  simpa only [exp_log hu₀] using hi (log u) ⟨h₁,h₂⟩

theorem slope_strict (hu : ¬Homogeneous φ ψ) : StrictMono (deriv (logVolume L φ ψ γ)) := by
  intro a b hab
  exact (slope_mono hL hφ hψ hγ he hf hh hab.le).lt_of_ne
    (fun h => hu ((slope_eq_iff hL hφ hψ hγ he hf hh hab).mp h))

theorem strictly_convex (hu : ¬Homogeneous φ ψ) : StrictConvexOn ℝ univ (logVolume L φ ψ γ) :=
  StrictMono.strictConvexOn_univ_of_deriv (logVolume_diff hL hφ hγ he).continuous
    (slope_strict hL hφ hψ hγ he hf hh hu)

#print axioms logVolume_diff
#print axioms slope_diff
#print axioms acceleration_zero_iff
#print axioms acceleration_nonneg
#print axioms slope_mono
#print axioms convex
#print axioms slope_constant
#print axioms slope_eq_iff
#print axioms slope_strict
#print axioms strictly_convex
end ADM.Gowdy.Cross.Convex
