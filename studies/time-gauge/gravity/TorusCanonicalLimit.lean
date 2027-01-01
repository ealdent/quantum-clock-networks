import TorusCanonicalUniform

/-! # A calibrated time evolution on the completed algebra, using one choice of finite preparations. -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open LatticeCharge (Site)
open AntiWick.Infinite (AllMode AllOcc Space neutral End)
open AntiWick.Infinite.Occupation (ParticleCap)
open Pair (gain waveAngle)
open Action (alpha beta)
open Real (exp)
variable {U V : Motion} {i : Site} {j : AllMode} {a b e f : ℂ}


open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open TwoPoint (between)
variable {s c a : ℝ} {u : Atlas s c}
variable (ρ : TorusQuantum.Width) (w : Window u a)
variable (A : Finset Site) (β : ScaleTT.Frame) (r t : Reading a)

theorem opposite (P Q : End) (U V : Physical) (x : ↥neutral) :
    ‖observe U P x - observe V P x‖ ≤
      ‖observe U Q x - observe V Q x‖ + 2 * (‖P-Q‖ * ‖x‖) := by
  have h (W : Physical) : dist (observe W P x) (observe W Q x) ≤ ‖P-Q‖ * ‖x‖ := by
    rw [observe_apply,observe_apply,W.symm.isometry.dist_eq,dist_eq_norm,
      ←ContinuousLinearMap.sub_apply]
    exact ((P-Q).le_opNorm _).trans_eq (by rw [W.norm_map])
  rw [←dist_eq_norm,←dist_eq_norm]
  have h' := (dist_triangle (observe U P x) (observe U Q x) (observe V P x)).trans
    (add_le_add (h U) ((dist_triangle _ (observe V Q x) _).trans (add_le_add le_rfl
      ((dist_comm _ _).trans_le (h V)))))
  exact h'.trans_eq (by ring)
private theorem tolerance {K : Set ↥neutral} (hK : IsCompact K) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, ∀ P Q : completed, ‖P.val-Q.val‖ < δ →
      2 * (‖P.val-Q.val‖ * ‖x‖) ≤ ε/2 := by
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn continuous_id.continuousOn
  refine ⟨ε/4/(|M|+1),by positivity,fun x hx P Q hPQ => ?_⟩
  have hx' : ‖x‖ ≤ |M|+1 := (hM x hx).trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
  have h := (mul_le_mul_of_nonneg_left hx' (norm_nonneg (P.val-Q.val))).trans
    ((lt_div_iff₀ (by positivity : 0 < |M|+1)).mp hPQ).le
  linarith only [h]

variable {ρ w} {S : ℝ → Finset Site}

theorem Fits.closed_limit (fit : Fits ρ w S) (P : completed) {K : Set ↥neutral}
    (hK : IsCompact K) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Pair.Matched s β →
      ∀ x ∈ K, ∀ r t : Reading a,
      ‖observe (experiment ρ w (S h) (atPlanck β h) r t) P.val x -
        observe (beam s c r t) P.val x‖ < ε := by
  obtain ⟨δ,hd,hb⟩ := tolerance hK he
  obtain ⟨Q,hQ⟩ := includeOp_approx P hd
  filter_upwards [fit.local_limit (region_ok Q).1 hK (half_pos he)] with h hh β hm x hx r t
  refine (opposite P.val (includeOp Q).val (experiment ρ w (S h) (atPlanck β h) r t) (beam s c r t) x).trans_lt
    ((add_lt_add_of_lt_of_le ?_ (hb x hx P (includeOp Q) hQ)).trans_eq (add_halves ε))
  exact hh β hm r t x hx

/-- A single small-Planck threshold works for both endpoints, all matched
frames, all inputs in a compact set and every probe in a norm compact family. -/
theorem Fits.uniform_limit (fit : Fits ρ w S) {J : Set completed} (hJ : IsCompact J) {K : Set ↥neutral}
    (hK : IsCompact K) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Pair.Matched s β →
      ∀ P ∈ J, ∀ x ∈ K, ∀ r t : Reading a,
      ‖observe (experiment ρ w (S h) (atPlanck β h) r t) P.val x -
        observe (beam s c r t) P.val x‖ < ε := by
  obtain ⟨δ,hd,hb⟩ := tolerance hK he
  obtain ⟨R,_,hR,hcov⟩ := @finite_cover_balls_of_compact (↥completed) _ J hJ δ hd
  have hf := (eventually_all_finite hR).mpr (fun Q _ => fit.closed_limit Q hK (half_pos he))
  filter_upwards [hf] with h hh β hm P hP x hx r t
  obtain ⟨Q,hQ,hPQ⟩ := mem_iUnion₂.mp (hcov hP)
  have hd' : dist P Q < δ := hPQ
  rw [completed_dist] at hd'
  exact (opposite P.val Q.val (experiment ρ w (S h) (atPlanck β h) r t) (beam s c r t) x).trans_lt
    ((add_lt_add_of_lt_of_le (hh Q hQ β hm x hx r t) (hb x hx P Q hd')).trans_eq (add_halves ε))


#print axioms opposite
#print axioms Fits.closed_limit
#print axioms Fits.uniform_limit

end ADM.Quantum.Osgood.Quadratic.Canonical
