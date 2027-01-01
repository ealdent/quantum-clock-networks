import TorusQuadraticSchrodingerEquation

/-! # Weak characterization, even without a domain assumption on the initial vector -/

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

variable {J : Set ℝ} {v : ℝ → Space} {r : ℝ}

/-- Weak Schrödinger equation tested on the common total-number domain. -/
def Solves (s c : ℝ) (A : Finset Site) (J : Set ℝ) (v : ℝ → Space) : Prop :=
  ∀ t ∈ J, ContinuousAt v t ∧ ∀ y : Space, ∀ hy : regular y,
    HasDerivAt (fun q => ⟪y,v q⟫_ℂ) (-Complex.I * ⟪H s c A y hy t,v t⟫_ℂ) t

theorem solves (s c : ℝ) (A : Finset Site) (r : ℝ) (x : Space) (J : Set ℝ) :
    Solves s c A J (fun q => propagate s c A r q x) := by
  intro t _
  refine ⟨((propagate_joint s c A x).comp (continuous_const.prodMk continuous_id)).continuousAt,
    fun y hy => ?_⟩
  have he (q : ℝ) (z : Space) :
      ⟪z,propagate s c A r q x⟫_ℂ = ⟪propagate s c A q r z,x⟫_ℂ := by
    rw [← (propagate s c A q r).inner_map_map,propagate_comp,propagate_self]
  simp only [he]
  have h := (propagate_source s c A t r hy).inner ℂ (hasDerivAt_const t x)
  simp only [inner_smul_left,Complex.conj_I,inner_zero_right,zero_add] at h
  exact h

private theorem pairing {w : ℝ → Space} {d : ℂ} (hv : ContinuousAt v t)
    (hw : HasDerivAt w y t)
    (hd : HasDerivAt (fun q => ⟪w t,v q⟫_ℂ) d t) :
    HasDerivAt (fun q => ⟪w q,v q⟫_ℂ) (⟪y,v t⟫_ℂ + d) t := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hw hd ⊢
  have ht : Tendsto (fun q : ℝ => t+q) (𝓝[≠] 0) (𝓝 t) := by
    simpa only [add_zero] using
      (tendsto_const_nhds (x:=t)).add (tendsto_nhdsWithin_of_tendsto_nhds
        (a:=(0:ℝ)) (s:={(0:ℝ)}ᶜ) tendsto_id)
  refine ((hw.inner (hv.tendsto.comp ht)).add hd).congr' (Eventually.of_forall fun q => ?_)
  simp only [Function.comp_apply,← Complex.coe_smul,inner_smul_left,Complex.conj_ofReal,
    smul_eq_mul,inner_sub_left]
  ring

theorem Solves.unique (h : Solves s c A J v)
    (ho : IsOpen J) (hc : Convex ℝ J) (hr : r ∈ J) (ht : t ∈ J) :
    v t = propagate s c A r t (v r) := by
  refine Action.ext _ fun y hy => ?_
  have hd (u : ℝ) (hu : u ∈ J) :
      HasDerivAt (fun q => ⟪propagate s c A r q y,v q⟫_ℂ) 0 u := by
    have hh := pairing (h u hu).1 (propagate_derivative s c A r u hy)
      ((h u hu).2 _ (propagate_preserves_regular s c A r u hy))
    refine hh.congr_deriv ?_
    rw [inner_smul_left,Complex.conj_neg_I,neg_mul,H,add_neg_cancel]
  have he := ho.is_const_of_deriv_eq_zero hc.isPreconnected
    (fun u hu => (hd u hu).differentiableAt.differentiableWithinAt)
    (fun u hu => (hd u hu).deriv) ht hr
  simpa only [propagate_self] using he

/-- A competing strong solution may take values anywhere in the
self-adjoint domains. No uniform number estimate on it is required. -/
theorem unique (ho : IsOpen J) (hc : Convex ℝ J) (hr : r ∈ J) (ht : t ∈ J)
    (hm : ∀ q ∈ J, v q ∈ (hamiltonian s c A q).D)
    (hd : ∀ q, ∀ hq : q ∈ J, HasDerivAt v
      ((-Complex.I) • (hamiltonian s c A q).H ⟨v q,hm q hq⟩) q) :
    v t = propagate s c A r t (v r) := by
  refine Solves.unique (s:=s) (c:=c) (A:=A) ?_ ho hc hr ht
  intro q hq
  refine ⟨(hd q hq).continuousAt,fun y hy => ?_⟩
  refine ((hasDerivAt_const q y).inner ℂ (hd q hq)).congr_deriv ?_
  rw [inner_zero_left,add_zero,inner_smul_right]
  exact congrArg (fun z : ℂ => -Complex.I * z) ((hamiltonian s c A q).symm
    ⟨y,regular_mem s c A q hy⟩ ⟨v q,hm q hq⟩).symm

#print axioms solves
#print axioms Solves.unique
#print axioms unique

end Schrodinger

end ADM.Quantum.Osgood.Quadratic
