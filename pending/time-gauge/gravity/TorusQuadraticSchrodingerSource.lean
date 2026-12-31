import TorusQuadraticSchrodingerGraph

/-! # Strong differentiation with respect to the source time -/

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

theorem cutoff_source (s c : ℝ) (A : Finset Site) (N : ℕ) (r t : ℝ) (x : Space) :
    HasDerivAt (fun q => (corePath s c A N).evolve 1 q t x)
      (Complex.I • (corePath s c A N).evolve 1 r t (core s c A N r x)) r := by
  let P := corePath s c A N
  let L := (ContinuousLinearMap.apply ℂ Space x).restrictScalars ℝ
  have hu : HasDerivAt (fun q => P.U 1 q t x)
      (-(P.U 1 r t (P.generator 1 r x))) r :=
    L.hasFDerivAt.comp_hasDerivAt r (P.U_reverse_derivative 1 r t)
  refine hu.congr_deriv ?_
  rw [P.generator_apply,Complex.ofReal_one,mul_one,map_smul,neg_smul,neg_neg]
  rfl

private theorem bridge (U V : Space ≃ₗᵢ[ℂ] Space) (x y z : Space) :
    dist (Complex.I • U x) (Complex.I • V z) ≤
      dist x y + dist (U y) (V y) + dist y x + dist x z := by
  rw [dist_eq_norm,← smul_sub,norm_smul,Complex.norm_I,one_mul,← dist_eq_norm]
  have h := (dist_triangle (U x) (U y) (V z)).trans (add_le_add le_rfl
    ((dist_triangle (U y) (V y) (V z)).trans (add_le_add le_rfl (dist_triangle (V y) (V x) (V z)))))
  rwa [U.isometry.dist_eq,V.isometry.dist_eq,V.isometry.dist_eq,← add_assoc,← add_assoc] at h

/-- Local uniform convergence also holds with a moving input H(r)x.
It is enough to test the strong limit on the one vector H(r₀)x near r₀. -/
theorem source_uniform (s c : ℝ) (A : Finset Site) (t : ℝ) (hx : regular x) :
    TendstoLocallyUniformlyOn
      (fun N r => Complex.I • (corePath s c A N).evolve 1 r t (core s c A N r x))
      (fun r => Complex.I • propagate s c A r t (H s c A x hx r)) atTop univ := by
  refine Metric.tendstoLocallyUniformlyOn_iff.mpr fun ε he r _ => ?_
  let a := max (|r|+1) |t|
  have hr : |r| < a := (lt_add_one _).trans_le (le_max_left ..)
  have hε : 0 < ε/4 := by positivity
  let y := H s c A x hx r
  let B := {q : ℝ | dist (H s c A x hx q) y < ε/4}
  have hB : B ∈ 𝓝 r :=
    (H_continuous s c A hx).continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hε)
  refine ⟨Icc (-a) a ∩ B,?_,?_⟩
  · rw [nhdsWithin_univ]
    exact inter_mem (Icc_mem_nhds (abs_lt.mp hr).1 (abs_lt.mp hr).2) hB
  filter_upwards [cutoff_uniform s c A a y hε,
    Metric.tendstoUniformlyOn_iff.mp (core_uniform s c A hx a) _ hε] with N hN hc q hq
  have h₁ : dist (H s c A x hx q) y < ε/4 := hq.2
  have h₂ : dist (propagate s c A q t y) ((corePath s c A N).evolve 1 q t y) < ε/4 := by
    rw [dist_comm,dist_eq_norm]
    exact hN q t (abs_le.mpr hq.1) (le_max_right ..)
  refine (bridge _ _ _ y _).trans_lt ?_
  have h₃ := hc q hq.1
  rw [dist_comm y]
  linarith only [h₁,h₂,h₃]

end Schrodinger

/-- The strong source derivative always applies H to a fixed input vector. -/
theorem propagate_source (s c : ℝ) (A : Finset Site) (r t : ℝ) (hx : regular x) :
    HasDerivAt (fun q => propagate s c A q t x)
      (Complex.I • propagate s c A r t
        ((hamiltonian s c A r).H ⟨x,regular_mem s c A r hx⟩)) r := by
  exact hasDerivAt_of_tendstoLocallyUniformlyOn
    (f:=fun N q => (corePath s c A N).evolve 1 q t x)
    isOpen_univ (Schrodinger.source_uniform s c A t hx)
    (Eventually.of_forall fun N q _ => Schrodinger.cutoff_source s c A N q t x)
    (fun q _ => cutoff_tendsto s c A q t x) (mem_univ r)

#print axioms Schrodinger.cutoff_source
#print axioms Schrodinger.source_uniform
#print axioms propagate_source

end ADM.Quantum.Osgood.Quadratic
