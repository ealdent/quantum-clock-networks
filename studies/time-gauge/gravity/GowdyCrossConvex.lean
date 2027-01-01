import GowdyCrossConvexClock

/-! # A convex geometric mean clock with an exact equality case

For periodic C² vacuum data on the positive cylinder, equality on any
nondegenerate chord is equivalent to spatial homogeneity for all time.
Otherwise the logarithm of the geometric mean of the spatial volume
density is strictly convex in logarithmic areal time.
-/
noncomputable section
namespace ADM.Gowdy.Cross.Convex
open Real Canonical Set
set_option maxHeartbeats 1000000
set_option maxRecDepth 2800

variable {φ ψ γ : Field} {L a b α β : ℝ}

private theorem affine_line {f : ℝ → ℝ} (hd : Differentiable ℝ f)
    (hc : ∀ x, deriv f x = deriv f 0) (x : ℝ) :
    f x = f 0 + x * deriv f 0 := by
  have h (u : ℝ) : HasDerivAt (fun y => f y - y * deriv f 0) 0 u := by
    refine ((hd u).hasDerivAt.sub ((hasDerivAt_id' u).mul_const _)).congr_deriv ?_
    rw [hc u,one_mul,sub_self]
  have he := is_const_of_deriv_eq_zero (fun u => (h u).differentiableAt)
    (fun u => (h u).deriv) x 0
  simpa only [zero_mul,sub_zero] using sub_eq_iff_eq_add.mp he

variable (hL : 0 < L) (hφ : Smooth2 φ) (hψ : Smooth2 ψ) (hγ : Smooth2 γ)
    (he : Equations φ ψ γ) (hf : Periodic φ) (hh : Periodic ψ)
include hL hφ hψ hγ he hf hh

theorem affine (hu : Homogeneous φ ψ) (τ : ℝ) :
    logVolume L φ ψ γ τ = logVolume L φ ψ γ 0 + τ * deriv (logVolume L φ ψ γ) 0 :=
  affine_line (logVolume_diff hL hφ hγ he)
    (fun u => slope_constant hL hφ hψ hγ he hf hh hu u 0) τ

theorem chord_eq_iff (hab : a ≠ b) (hα : 0 < α) (hβ : 0 < β) (hs : α+β = 1) :
    logVolume L φ ψ γ (α*a+β*b) =
      α * logVolume L φ ψ γ a + β * logVolume L φ ψ γ b ↔ Homogeneous φ ψ := by
  constructor
  · intro hz
    by_contra hn
    have hlt := (strictly_convex hL hφ hψ hγ he hf hh hn).2
      (mem_univ a) (mem_univ b) hab hα hβ hs
    exact hlt.ne hz
  · intro hu
    have h := affine hL hφ hψ hγ he hf hh hu
    rw [h (α*a+β*b),h a,h b]
    linear_combination -logVolume L φ ψ γ 0 * hs

theorem strict_iff :
    StrictConvexOn ℝ univ (logVolume L φ ψ γ) ↔ ¬Homogeneous φ ψ := by
  refine ⟨?_,strictly_convex hL hφ hψ hγ he hf hh⟩
  intro hv hu
  have h : (0:ℝ) < 1/2 := by norm_num
  have hs : (1:ℝ)/2 + 1/2 = 1 := by norm_num
  exact (hv.2 (mem_univ 0) (mem_univ 1) zero_ne_one h h hs).ne
    ((chord_eq_iff hL hφ hψ hγ he hf hh zero_ne_one h h hs).mpr hu)

theorem affine_iff :
    (∃ q p : ℝ, ∀ τ, logVolume L φ ψ γ τ = q + τ*p) ↔ Homogeneous φ ψ := by
  constructor
  · rintro ⟨q,p,h⟩
    apply (chord_eq_iff hL hφ hψ hγ he hf hh zero_ne_one
      (show (0:ℝ) < 1/2 by norm_num) (show (0:ℝ) < 1/2 by norm_num) (by norm_num)).mp
    simp only [h]
    ring
  · exact fun hu => ⟨_,_,affine hL hφ hψ hγ he hf hh hu⟩

#print axioms affine
#print axioms chord_eq_iff
#print axioms strict_iff
#print axioms affine_iff
end ADM.Gowdy.Cross.Convex
