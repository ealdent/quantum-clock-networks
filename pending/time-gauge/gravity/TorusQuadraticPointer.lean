import TorusQuadraticPointerCross

/-! # Uniform cross-time suppression for norm compact families of probes -/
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


private theorem approximate {J : Set completed} (hJ : IsCompact J) (he : 0 < ε) :
    ∃ R : Set instruments, R.Finite ∧ ∀ P ∈ J, ∃ Q ∈ R, ‖P.val-Q.val‖ < ε := by
  obtain ⟨T,_,hT,hcov⟩ := @finite_cover_balls_of_compact (↥completed) _ J hJ _ (half_pos he)
  choose Q hQ using fun P : completed => includeOp_approx P (half_pos he)
  refine ⟨Q '' T,hT.image Q,fun P hP => ?_⟩
  obtain ⟨A,hA,hPA⟩ := mem_iUnion₂.mp (hcov hP)
  have hd : dist P A < ε/2 := hPA
  rw [completed_dist] at hd
  exact ⟨Q A,⟨A,hA,rfl⟩,(norm_sub_le_norm_sub_add_norm_sub _ A.val _).trans_lt
    ((add_lt_add hd (hQ A)).trans_eq (add_halves ε))⟩

private theorem cross_close (P Q : End) (x y : ↥neutral) {M : ℝ}
    (hx : ‖x‖ ≤ M) (hy : ‖y‖ ≤ M) :
    ‖⟪x,P y⟫_ℂ‖ ≤ M^2 * ‖P-Q‖ + ‖⟪x,Q y⟫_ℂ‖ := by
  have hm := (norm_nonneg x).trans hx
  refine (norm_le_norm_sub_add _ ⟪x,Q y⟫_ℂ).trans (add_le_add ?_ le_rfl)
  rw [← inner_sub_right,← ContinuousLinearMap.sub_apply]
  refine (norm_inner_le_norm _ _).trans ?_
  refine (mul_le_mul hx ((P-Q).le_opNorm _)
    (norm_nonneg _) hm).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hy (norm_nonneg (P-Q))) hm).trans_eq ?_
  ring

variable (ρ : TorusQuantum.Width) (w : Window u a)

/-- Cross-time matrix elements vanish uniformly for norm compact sets of
observables in the completed algebra. Neither vector has to be a vacuum.
The times, probes, inputs and matched frames can vary with h. -/
theorem uniform_cross (hK : IsCompact K) {J : Set completed} (hJ : IsCompact J)
    (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β γ : ScaleTT.Frame, Pair.Matched s β → Pair.Matched s γ →
      ∀ x ∈ K, ∀ y ∈ K, ∀ r t : Reading a, δ ≤ |r.val-t.val| → ∀ P ∈ J,
      ‖⟪clockU (atPlanck β h) ρ w r x,P.val (clockU (atPlanck γ h) ρ w t y)⟫_ℂ‖ < ε := by
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn continuousOn_id
  let M := |B| + 1
  have hm : 0 < M := by unfold M; positivity
  have hN (z : ↥neutral) (hz : z ∈ K) : ‖z‖ ≤ M :=
    (hB z hz).trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
  obtain ⟨R,hR,hcov⟩ := approximate hJ (div_pos (half_pos he) (sq_pos_of_pos hm))
  have ha := (eventually_all_finite hR).mpr (fun Q _ =>
    local_cross ρ w hK (region Q) ‖Q.val‖ hd (half_pos he))
  filter_upwards [ha] with h hh β γ hβ hγ x hx y hy r t hrt P hP
  obtain ⟨Q,hQ,hPQ⟩ := hcov P hP
  have h₁ := hh Q hQ β γ hβ hγ x hx y hy r t hrt Q.val (region_ok Q).1 le_rfl
  have h₂ := (lt_div_iff₀' (sq_pos_of_pos hm)).mp hPQ
  exact (cross_close P.val Q.val _ _
    (((clockU (atPlanck β h) ρ w r).norm_map x).trans_le (hN x hx))
    (((clockU (atPlanck γ h) ρ w t).norm_map y).trans_le (hN y hy))).trans_lt
    ((add_lt_add h₂ h₁).trans_eq (add_halves ε))

#print axioms uniform_cross
end ADM.Quantum.Osgood.Quadratic.Pointer
