import TorusQuadraticTwoPointLocal
import TorusQuadraticClosure

/-! # Two arbitrary readings for the completed algebra of physical probes -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.TwoPoint
open Filter Set MeasureTheory
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
open Real (exp log)
open LatticeCharge (Site)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open AntiWick (Fock)
open AntiWick.Infinite (AllMode neutral Space End)
open AntiWick.Infinite.Occupation (ParticleCap)
open Noise (meter)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
variable {a s c t L r p : ℝ} {u : Atlas s c}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {w : Window u a} {S A : Finset Site} {l : ℝ}
  {x : ↥neutral}

variable (ρ : TorusQuantum.Width) (w : Window u a)

/-- The actual Heisenberg pullback and the limiting action have a common
Lipschitz bound in the probe. No compactness of transported states enters. -/
theorem probe_bound (P Q : completed) (h : ℝ) (β : ScaleTT.Frame)
    (x : ↥neutral) (r t : Reading a) :
    ‖pull (between (clockU (atPlanck β h) ρ w) r) P.val t t x - (closedDynamics w r t P).val x‖ ≤
    ‖pull (between (clockU (atPlanck β h) ρ w) r) Q.val t t x - (closedDynamics w r t Q).val x‖ +
      2 * (‖P.val-Q.val‖ * ‖x‖) := by
  rw [pull_dist,pull_dist]
  let U := between (clockU (atPlanck β h) ρ w) r t
  let A := (closedDynamics w r t P).val
  let B := (closedDynamics w r t Q).val
  have ha : dist (P.val (U x)) (Q.val (U x)) ≤ ‖P.val-Q.val‖ * ‖x‖ := by
    rw [dist_eq_norm,← ContinuousLinearMap.sub_apply]
    exact ((P.val-Q.val).le_opNorm _).trans_eq (by rw [U.norm_map])
  have hb : dist (U (B x)) (U (A x)) ≤ ‖P.val-Q.val‖ * ‖x‖ := by
    rw [U.isometry.dist_eq,dist_comm,dist_eq_norm,← ContinuousLinearMap.sub_apply]
    exact ((A-B).le_opNorm x).trans_eq
      (congrArg (fun z : ℝ => z * ‖x‖) (closedDynamics_sub w r t P Q))
  have ht := (dist_triangle (P.val (U x)) (Q.val (U x)) (U (A x))).trans
    (add_le_add ha ((dist_triangle (Q.val (U x)) (U (B x)) (U (A x))).trans
      (add_le_add le_rfl hb)))
  exact ht.trans_eq (by dsimp [U,B]; ring)

private theorem tolerance {K : Set ↥neutral} (hK : IsCompact K) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, ∀ P Q : completed, ‖P.val-Q.val‖ < δ →
      2 * (‖P.val-Q.val‖ * ‖x‖) ≤ ε/2 := by
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn continuous_id.continuousOn
  refine ⟨ε/4/(|M|+1),by positivity,fun x hx P Q hPQ => ?_⟩
  have hx' : ‖x‖ ≤ |M|+1 := (hM x hx).trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
  have h := (mul_le_mul_of_nonneg_left hx' (norm_nonneg (P.val-Q.val))).trans
    ((lt_div_iff₀ (by positivity : 0 < |M|+1)).mp hPQ).le
  linarith only [h]

/-- The limiting action is the isometric star automorphism on the norm
closure of the physical finite-mode probes, uniformly on compact inputs. -/
theorem closed_limit (P : completed) {K : Set ↥neutral}
    (hK : IsCompact K) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Pair.Matched s β →
      ∀ x ∈ K, ∀ r t : Reading a,
      ‖pull (between (clockU (atPlanck β h) ρ w) r) P.val t t x - (closedDynamics w r t P).val x‖ < ε := by
  obtain ⟨δ,hd,hb⟩ := tolerance hK he
  obtain ⟨Q,hQ⟩ := includeOp_approx P hd
  filter_upwards [local_limit ρ w (region_ok Q).1 hK (half_pos he)] with h hh β hm x hx r t
  refine (probe_bound ρ w P (includeOp Q) h β x r t).trans_lt
    ((add_lt_add_of_lt_of_le ?_ (hb x hx P (includeOp Q) hQ)).trans_eq (add_halves ε))
  rw [closedDynamics_include,includeOp_val,includeOp_val,dynamics_apply w r t Q (region_ok Q).1]
  exact hh β hm x hx r t r.property t.property

/-- A single small-Planck threshold works for both endpoints, all matched
frames, all inputs in a compact set and every probe in a norm compact family. -/
theorem uniform_limit {J : Set completed} (hJ : IsCompact J) {K : Set ↥neutral}
    (hK : IsCompact K) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Pair.Matched s β →
      ∀ P ∈ J, ∀ x ∈ K, ∀ r t : Reading a,
      ‖pull (between (clockU (atPlanck β h) ρ w) r) P.val t t x - (closedDynamics w r t P).val x‖ < ε := by
  obtain ⟨δ,hd,hb⟩ := tolerance hK he
  obtain ⟨R,_,hR,hcov⟩ := @finite_cover_balls_of_compact (↥completed) _ J hJ δ hd
  have hf := (eventually_all_finite hR).mpr (fun Q _ => closed_limit ρ w Q hK (half_pos he))
  filter_upwards [hf] with h hh β hm P hP x hx r t
  obtain ⟨Q,hQ,hPQ⟩ := mem_iUnion₂.mp (hcov hP)
  have hd' : dist P Q < δ := hPQ
  rw [completed_dist] at hd'
  exact (probe_bound ρ w P Q h β x r t).trans_lt
    ((add_lt_add_of_lt_of_le (hh Q hQ β hm x hx r t) (hb x hx P Q hd')).trans_eq (add_halves ε))

#print axioms probe_bound
#print axioms closed_limit
#print axioms uniform_limit
end ADM.Quantum.Osgood.Quadratic.TwoPoint
