import TorusQuadraticSchrodingerSource

/-! # Schrödinger equation in the strong Hilbert-space topology -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic
open Filter Set MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate
open LatticeCharge (Site)
open AntiWick (Fock basis basis_left basis_right)
open AntiWick.Infinite (AllMode AllOcc Space)
open AntiWick.Infinite.Occupation (ParticleCap raised)
open ContinuousLinearMap (adjoint)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
variable {s c t a k ε : ℝ} {x y : Space} {n m N : ℕ} {A : Finset Site} {i : Site}
open AntiWick.Infinite.Occupation (fock_mass)
open Essential (hamiltonian Weak stop stop_tendsto stop_cap)
namespace Schrodinger

/-- Joint strong continuity applied to a vector varying with both endpoints. -/
theorem varying {ι : Type} {l : Filter ι} {z : ι → Space} {p q : ι → ℝ}
    {r : ℝ} (s c : ℝ) (A : Finset Site) (hp : Tendsto p l (𝓝 r))
    (hq : Tendsto q l (𝓝 t)) (hz : Tendsto z l (𝓝 x)) :
    Tendsto (fun i => propagate s c A (p i) (q i) (z i)) l
      (𝓝 (propagate s c A r t x)) := by
  have h : Tendsto (fun i => propagate s c A (p i) (q i) x) l (𝓝 (propagate s c A r t x)) :=
    ((propagate_joint s c A x).tendsto _).comp (hp.prodMk_nhds hq)
  refine h.congr_dist ?_
  have hv := (tendsto_const_nhds (x:=x)).dist hz
  rw [dist_self] at hv
  exact hv.congr' (Eventually.of_forall fun i =>
    ((propagate s c A (p i) (q i)).isometry.dist_eq x (z i)).symm)

/-- Multiply a difference quotient at the initial endpoint by the inverse
short-time propagator. This requires only strong continuity of the propagator. -/
theorem reverse_slope (s c : ℝ) (A : Finset Site) (r t : ℝ) (x y : Space)
    (h : HasDerivAt (fun q => propagate s c A q t (propagate s c A r t x)) y t) :
    HasDerivAt (fun q => propagate s c A r q x) (-y) t := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at h ⊢
  simp only [propagate_self] at h
  have ht : Tendsto (fun d : ℝ => t+d) (𝓝[≠] 0) (𝓝 t) := by
    simpa only [add_zero] using
      (tendsto_const_nhds (x:=t)).add (tendsto_nhdsWithin_of_tendsto_nhds
        (a:=(0:ℝ)) (s:={(0:ℝ)}ᶜ) tendsto_id)
  have hl := varying s c A (tendsto_const_nhds (x:=t)) ht h.neg
  rw [propagate_self] at hl
  refine hl.congr' (Eventually.of_forall fun d => ?_)
  rw [map_neg,← Complex.coe_smul,map_smul,Complex.coe_smul,map_sub,
    propagate_comp,propagate_self,propagate_comp,← smul_neg,neg_sub]

end Schrodinger

theorem propagate_mem (s c : ℝ) (A : Finset Site) (r t : ℝ) (hx : regular x) :
    propagate s c A r t x ∈ (hamiltonian s c A t).D :=
  regular_mem s c A t (propagate_preserves_regular s c A r t hx)

/-- Strong solution on the initial number domain, with the generator
of the actual self-adjoint graph. -/
theorem propagate_derivative (s c : ℝ) (A : Finset Site) (r t : ℝ) (hx : regular x) :
    HasDerivAt (fun q => propagate s c A r q x)
      ((-Complex.I) • (hamiltonian s c A t).H
        ⟨propagate s c A r t x,propagate_mem s c A r t hx⟩) t := by
  have h := propagate_source s c A t t (propagate_preserves_regular s c A r t hx)
  rw [propagate_self] at h
  rw [neg_smul]
  exact Schrodinger.reverse_slope s c A r t x _ h

theorem propagate_schrodinger (s c : ℝ) (A : Finset Site) (r t : ℝ) (hx : regular x) :
    Complex.I • deriv (fun q => propagate s c A r q x) t =
      (hamiltonian s c A t).H ⟨propagate s c A r t x,propagate_mem s c A r t hx⟩ := by
  rw [(propagate_derivative s c A r t hx).deriv,smul_smul,mul_neg,Complex.I_mul_I,neg_neg,one_smul]

#print axioms Schrodinger.reverse_slope
#print axioms propagate_mem
#print axioms propagate_derivative
#print axioms propagate_schrodinger

end ADM.Quantum.Osgood.Quadratic
