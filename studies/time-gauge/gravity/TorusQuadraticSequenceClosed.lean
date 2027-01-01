import TorusQuadraticSequenceVariable
import TorusQuadraticClosure

/-! # Nonlinear limit for each element of the completed wave algebra -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Sequence
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
open LatticeCharge (Site)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open AntiWick.Infinite (neutral End)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
variable {s c a C ε : ℝ} {u : Atlas s c} {A : Finset Site} {K : Set ↥neutral}

def origin (w : Window u a) : Reading a := ⟨0, by rw [abs_zero]; exact w.pos.le⟩

private theorem small_approx (P : completed) (hK : IsCompact K) (he : 0 < ε) :
    ∃ Q : instruments, ∀ x ∈ K, ‖P.val - Q.val‖ * ‖x‖ < ε := by
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn continuousOn_id
  have h : 0 < |B| + 1 := by positivity
  obtain ⟨Q,hQ⟩ := includeOp_approx P (div_pos he h)
  refine ⟨Q, fun x hx => ?_⟩
  have hx' : ‖x‖ ≤ |B| + 1 :=
    (hB x hx).trans ((le_abs_self B).trans (le_add_of_nonneg_right zero_le_one))
  exact (mul_le_mul_of_nonneg_left hx' (norm_nonneg (P.val - Q.val))).trans_lt ((lt_div_iff₀ h).mp hQ)

private theorem three_errors {x y z u : ↥neutral} (h1 : dist x y < ε/3)
    (h2 : dist y z < ε/3) (h3 : dist u z < ε/3) : dist x u < ε := by
  rw [dist_comm u z] at h3
  exact (dist_triangle x y u).trans_lt
    ((add_lt_add h1 ((dist_triangle y z u).trans_lt (add_lt_add h2 h3))).trans_eq (by ring))

theorem pull_diff (U : ℝ → ↥neutral ≃ₗᵢ[ℂ] ↥neutral) (P Q : End) (t : ℝ) (x : ↥neutral) :
    dist (pull U P t t x) (pull U Q t t x) ≤ ‖P - Q‖ * ‖x‖ := by
  rw [pull,pull,(U t).symm.isometry.dist_eq,dist_eq_norm,← ContinuousLinearMap.sub_apply]
  exact ((P-Q).le_opNorm _).trans_eq (by rw [LinearIsometryEquiv.norm_map])

variable (ρ : TorusQuantum.Width) (w : Window u a)

theorem closed_transport (P : completed) (Q : instruments) (t : Reading a) (x : ↥neutral) :
    dist ((closedDynamics w (origin w) t P).val x)
      (transport s c (region Q) 0 t.val Q.val x) ≤ ‖P.val - Q.val‖ * ‖x‖ := by
  have h := closedDynamics_sub_include w (origin w) t P Q
  rw [dynamics_apply w _ _ Q (region_ok Q).1] at h
  rw [dist_eq_norm, ← ContinuousLinearMap.sub_apply]
  exact (ContinuousLinearMap.le_opNorm _ x).trans_eq (congrArg (· * ‖x‖) h)

/-- The extended automorphism depends strongly continuously on the
interrogation time, even for observations without finite support. -/
theorem closed_continuous (P : completed) (x : ↥neutral) :
    Continuous (fun t : Reading a => (closedDynamics w (origin w) t P).val x) := by
  refine continuous_iff_continuousAt.mpr fun t => Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨Q,hQ⟩ := small_approx P (isCompact_singleton (x:=x)) (show 0 < ε/3 by positivity)
  have hc : Continuous (fun v : Reading a => transport s c (region Q) 0 v.val Q.val x) :=
    transport_continuous s c _ continuous_const continuous_subtype_val continuous_const _
  filter_upwards [Metric.tendsto_nhds.mp (hc.tendsto t) (ε/3) (by positivity)] with v hv
  exact three_errors ((closed_transport w P Q v x).trans_lt (hQ x (mem_singleton x))) hv
    ((closed_transport w P Q t x).trans_lt (hQ x (mem_singleton x)))

/-- One fixed element of the norm completion. Uniformity is joint in
all matched frames, all compact inputs and all times in the slab. -/
theorem closed_limit (P : completed) (hK : IsCompact K) (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Pair.Matched s β →
      ∀ x ∈ K, ∀ t, ∀ ht : |t| ≤ a,
      ‖pull (clockU (atPlanck β h) ρ w) P.val t t x -
        (closedDynamics w (origin w) ⟨t,ht⟩ P).val x‖ < ε := by
  have hε : 0 < ε/3 := by positivity
  obtain ⟨Q,hQ⟩ := small_approx P hK hε
  filter_upwards [local_limit ρ w (region_ok Q).1 hK hε] with h hh β hm x hx t ht
  rw [← dist_eq_norm]
  exact three_errors ((pull_diff _ P.val Q.val t x).trans_lt (hQ x hx))
    (by rw [dist_eq_norm]; exact hh β hm x hx t ht)
    ((closed_transport w P Q ⟨t,ht⟩ x).trans_lt (hQ x hx))

#print axioms closed_continuous
#print axioms closed_limit

end ADM.Quantum.Osgood.Quadratic.Sequence
