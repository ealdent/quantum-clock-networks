import GowdyVolumeEnvelopeBase

/-! # The exact energy balance along Schrödinger evolution

At every nonzero signed scale, the operator kP + C is k times the
instantaneous Hamiltonian. The derivatives from the two evolved vectors
cancel exactly, even without commutativity at distinct times.
-/
noncomputable section
namespace ADM.Gowdy.VolumeEnvelope
open History Filter Set MeasureTheory
open ADM.Quantum.TorusUnitary
open VolumeProp VolumeGraph
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1000000
set_option maxRecDepth 2800

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private theorem balance {k t : ℝ} {u : ℝ → E} {T : ℝ → E →L[ℂ] E} {d H : E →L[ℂ] E}
    (hu : HasDerivAt u ((-Complex.I) • H (u t)) t)
    (hT : HasDerivAt T d t) (hs : IsSelfAdjoint (T t)) (hh : T t = k • H) :
    HasDerivAt (fun r => (⟪u r,T r (u r)⟫_ℂ).re) (⟪u t,d (u t)⟫_ℂ).re t := by
  let L := ContinuousLinearMap.restrictScalarsL ℂ E E ℝ ℝ
  have he := L.hasFDerivAt.comp_hasDerivAt t hT
  have hy : HasDerivAt (fun r => T r (u r))
      (d (u t) + T t ((-Complex.I) • H (u t))) t := he.clm_apply hu
  have hd := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hu.inner ℂ hy)
  refine hd.congr_deriv ?_
  change Complex.re (⟪u t,d (u t) + T t ((-Complex.I) • H (u t))⟫_ℂ +
    ⟪(-Complex.I) • H (u t),T t (u t)⟫_ℂ) = _
  apply congrArg Complex.re
  have hsym : ⟪u t,T t ((-Complex.I) • H (u t))⟫_ℂ =
      ⟪T t (u t),(-Complex.I) • H (u t)⟫_ℂ := (hs.isSymmetric _ _).symm
  rw [inner_add_right,hsym,hh,ContinuousLinearMap.smul_apply,← Complex.coe_smul,
    inner_smul_left,inner_smul_right,inner_smul_left,inner_smul_right,
    Complex.conj_ofReal,map_neg,Complex.conj_I]
  ring

variable {N : ℕ} [NeZero N] (A : VolumeGraph.Lattice N E)

def tracked (k a : ℝ) (x : E) (t : ℝ) := excess A k t (U (model A) k a t x)

theorem tracked_initial (k a : ℝ) (x : E) : tracked A k a x a = excess A k a x := by
  rw [tracked,VolumeProp.self]

theorem tracked_derivative {k : ℝ} (hk : k ≠ 0) (a : ℝ) (x : E) (t : ℝ) :
    HasDerivAt (tracked A k a x) (production A t (U (model A) k a t x)) t := by
  have hd := balance (VolumeProp.derivative (model A) k a t x) (work_deriv A k t)
    (work_sa A k t) (work_eq A hk t)
  have h (r : ℝ) : tracked A k a x r =
      (⟪U (model A) k a r x,work A k r (U (model A) k a r x)⟫_ℂ).re +
      k^2/2 * ‖x‖^2 := by
    rw [tracked,excess,LinearIsometryEquiv.norm_map]
  rw [funext h]
  exact hd.add_const _

theorem tracked_monotone {k : ℝ} (hk : k ≠ 0) (a : ℝ) (x : E) :
    Monotone (tracked A k a x) := by
  have h := tracked_derivative A hk a x
  refine monotone_of_deriv_nonneg (fun s => (h s).differentiableAt) fun s => ?_
  rw [(h s).deriv]
  exact (production_bounds A s _).1

theorem weighted_antitone {k : ℝ} (hk : k ≠ 0) (a : ℝ) (x : E) :
    Antitone (fun t => Real.exp (-4*t) * tracked A k a x t) := by
  have h (s : ℝ) := (((hasDerivAt_id' s).const_mul (-4)).exp).mul
    (tracked_derivative A hk a x s)
  refine antitone_of_deriv_nonpos (fun s => (h s).differentiableAt) fun s => ?_
  change deriv ((fun t : ℝ => Real.exp (-4*t)) * tracked A k a x) s ≤ 0
  rw [(h s).deriv]
  let y := U (model A) k a s x
  have hq : production A s y ≤ 4 * tracked A k a x s := by
    unfold tracked
    linarith only [(production_bounds A s y).2,(comparison A k s y).1]
  change Real.exp (-4*s)*(-4*1) * tracked A k a x s +
    Real.exp (-4*s) * production A s y ≤ 0
  linarith only [mul_le_mul_of_nonneg_left hq (Real.exp_pos (-4*s)).le]

theorem tracked_forward {k : ℝ} (hk : k ≠ 0) {a t : ℝ} (hat : a ≤ t) (x : E) :
    tracked A k a x t ≤ Real.exp (4*(t-a)) * excess A k a x := by
  have h := weighted_antitone A hk a x hat
  dsimp only at h
  rw [tracked_initial] at h
  apply le_of_mul_le_mul_left _ (Real.exp_pos (-4*t))
  rw [← mul_assoc,← Real.exp_add,show -4*t+4*(t-a) = -4*a by ring]
  exact h

theorem tracked_backward {k : ℝ} (hk : k ≠ 0) {a t : ℝ} (hta : t ≤ a) (x : E) :
    tracked A k a x t ≤ excess A k a x :=
  (tracked_monotone A hk a x hta).trans_eq (tracked_initial A k a x)

#print axioms tracked
#print axioms tracked_initial
#print axioms tracked_derivative
#print axioms tracked_monotone
#print axioms weighted_antitone
#print axioms tracked_forward
#print axioms tracked_backward

end ADM.Gowdy.VolumeEnvelope
