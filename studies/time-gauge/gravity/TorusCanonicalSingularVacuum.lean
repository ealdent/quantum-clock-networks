import TorusCanonicalSingularWedge

/-! Exact exclusion of a global implementation and a quantitative bound
for a finite calibration at any time, including the initial time. -/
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

theorem vacuum_empty (i : Site) (μ : AllOcc) (h : left i ∈ μ) : vacuum.val μ = 0 := by
  have hm : μ ≠ 0 := fun he => (Multiset.notMem_zero _ (he ▸ h))
  change basis AllMode 0 μ = 0
  rw [←basis_left,orthonormal_iff_ite.mp (basis AllMode).orthonormal,if_neg hm]

/-- No full-space admissible unitary realizes the rows, even with a
different chosen time at each site and with finitely many sites excused. -/
theorem no_global (s : ℝ) (hc : c ≠ 0) (S : Finset Site) (τ : Site → ℝ)
    (hu : Admissible U) :
    ¬ ∀ i ∉ S, Row U i (sendA (1/gain s c i) (τ i)) (sendB (1/gain s c i) (τ i)) := by
  intro hr
  have hz := no_prepared (S:=S) (s:=s) (c:=c) (y:=U vacuum.val)
    (fun i hi => prepared hc hu (hr i hi) (regular_basis 0) (vacuum_empty i))
  have hnorm : ‖U vacuum.val‖ = 1 := (U.norm_map _).trans vacuum_unit
  rw [hz,norm_zero] at hnorm
  exact zero_ne_one hnorm

theorem active_bound (hc : c ≠ 0) (h : Calibrated s c A t U) (hs : wedge n ⊆ A)
    (hv : regular v.val) (he : ∀ i ∈ wedge n, ∀ μ, left i ∈ μ → v.val μ = 0) :
    ‖clear (wedge n) (h.good.restrict v)‖^2 ≤ decay s c n * ‖v‖^2 := by
  have h₁ := mul_le_mul_of_nonneg_right (exponential s c n)
    (sq_nonneg ‖clear (wedge n) (h.good.restrict v)‖)
  rw [one_mul,mul_assoc] at h₁
  exact h₁.trans (mul_le_mul_of_nonneg_left (vector_bound hc h hs hv he) (Real.exp_pos _).le)

theorem vacuum_bound (hc : c ≠ 0) (h : Calibrated s c A t U) (hs : wedge n ⊆ A) :
    ‖observe h.good.restrict (clear (wedge n)) vacuum‖^2 ≤ decay s c n := by
  rw [observe_apply,LinearIsometryEquiv.norm_map]
  simpa only [vacuum_unit,one_pow,mul_one] using
    active_bound hc h hs (v:=vacuum) (regular_basis 0) (fun i _ => vacuum_empty i)

private theorem regular_project (F : Finset AllOcc) (x : Space) :
    regular (AntiWick.project F x) := by
  apply regular_of_cap (n:=F.sup Multiset.card)
  intro μ h
  have hm : μ ∈ F := by
    by_contra hn
    exact h (by rw [AntiWick.project_coeff,if_neg hn])
  exact Finset.le_sup (f:=Multiset.card) hm

/-- No number domain hypothesis or support restriction on spectator modes. -/
theorem quiet_bound (hc : c ≠ 0) (h : Calibrated s c A t U) (hs : wedge n ⊆ A)
    (he : ∀ i ∈ wedge n, ∀ μ, left i ∈ μ → v.val μ = 0) :
    ‖clear (wedge n) (h.good.restrict v)‖ ≤ Real.sqrt (decay s c n) * ‖v‖ := by
  have hv (F : Finset AllOcc) : AntiWick.project F v.val ∈ neutral := by
    intro μ hμ
    rw [AntiWick.project_coeff,v.property μ hμ,ite_self]
  let w (F : Finset AllOcc) : ↥neutral := ⟨_,hv F⟩
  have ht : Tendsto w atTop (𝓝 v) := by
    apply tendsto_subtype_rng.mpr
    change Tendsto (fun F => AntiWick.project F v.val) atTop (𝓝 v.val)
    simp only [AntiWick.project_apply]
    exact (basis AllMode).hasSum_repr v.val
  have hc' := (((clear (wedge n)).continuous.tendsto _).comp
    ((h.good.restrict.continuous.tendsto _).comp ht)).norm
  refine le_of_tendsto_of_tendsto' hc'
    (ht.norm.const_mul (Real.sqrt (decay s c n))) (fun F => ?_)
  have hi (i : Site) (hi : i ∈ wedge n) (μ : AllOcc) (hm : left i ∈ μ) :
      (w F).val μ = 0 := by
    change AntiWick.project F v.val μ = 0
    rw [AntiWick.project_coeff,he i hi μ hm,ite_self]
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  rw [mul_pow,Real.sq_sqrt (show 0 ≤ decay s c n from (Real.exp_pos _).le)]
  exact active_bound hc h hs (regular_project F v.val) hi

#print axioms no_global
#print axioms vacuum_bound
#print axioms quiet_bound

end ADM.Quantum.Osgood.Quadratic.Canonical.Escape
