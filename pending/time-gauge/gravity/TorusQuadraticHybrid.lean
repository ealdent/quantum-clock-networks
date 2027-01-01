import TorusQuadraticReference
import TorusQuadraticPassive

/-! # Uniform control of the spectator-corrected comparison on compact sets. -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open LatticeCharge (Site)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open AntiWick.Infinite (AllMode neutral End Space)
open TorusUnitary (Path)
open TorusUnitary (Limit)
open AntiWick.Infinite (AllOcc)
open AntiWick.Infinite.Occupation (ParticleCap)
variable {a s c : ℝ} {u : Atlas s c}

variable (ρ : TorusQuantum.Width) (w : Window u a) (A : Finset Site)

theorem hybrid_lip (β : ScaleTT.Frame)
    (x y : ↥neutral) (h t : ℝ) :
    hybridError ρ w A x (atPlanck β h) t ≤ hybridError ρ w A y (atPlanck β h) t + 2 * ‖x-y‖ := by
  let U := clockU (atPlanck β h) ρ w t
  let V := hybrid ρ w A (atPlanck β h) t
  have he := (dist_triangle (U x) (U y) (V x)).trans (add_le_add le_rfl
    (dist_triangle (U y) (V y) (V x)))
  rw [U.isometry.dist_eq,V.isometry.dist_eq,dist_comm y x] at he
  simp only [dist_eq_norm] at he
  exact he.trans_eq (by change _ = ‖U y - V y‖ + 2 * ‖x-y‖; ring)

theorem hybrid_compact {K : Set ↥neutral} {ε : ℝ} (hK : IsCompact K)
    (he : 0 < ε) : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Pair.Matched s β →
      ∀ x ∈ K, ∀ t, |t| ≤ a → hybridError ρ w A x (atPlanck β h) t < ε := by
  obtain ⟨R,_,hR,hcov⟩ := hK.finite_cover_balls (show 0 < ε/4 by positivity)
  have hf := (eventually_all_finite hR).mpr (fun x _ => approximate ρ w A x (half_pos he))
  filter_upwards [hf] with h hh β hm x hx t ht
  obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (hcov hx)
  have hd := Metric.mem_ball.mp hxy
  rw [dist_eq_norm] at hd
  exact (hybrid_lip ρ w A β x y h t).trans_lt (by linarith only [hd,hh y hy β hm t ht])

theorem strong_transfer {P : End} (hp : Supported A P) (β : ScaleTT.Frame)
    (x y : ↥neutral) (t : ℝ) :
    ‖pull (clockU β ρ w) P t t x - y‖ ≤
      ‖pull (physicalU s c A 0) P t t x - y‖ +
      ‖P‖ * hybridError ρ w A x β t + hybridError ρ w A y β t := by
  rw [← cancel ρ w A hp β,pull_dist,pull_dist]
  unfold hybridError
  rw [← dist_eq_norm,← dist_eq_norm]
  let U := clockU β ρ w t
  let V := hybrid ρ w A β t
  have h := (dist_triangle (P (U x)) (P (V x)) (U y)).trans
    (add_le_add le_rfl (dist_triangle (P (V x)) (V y) (U y)))
  have h' : dist (P (U x)) (P (V x)) ≤ ‖P‖ * dist (U x) (V x) := by
    rw [dist_eq_norm,← map_sub,dist_eq_norm]
    exact P.le_opNorm _
  rw [dist_comm (V y) (U y)] at h
  exact h.trans ((add_le_add h' le_rfl).trans_eq (by dsimp [U,V]; ac_rfl))
#print axioms hybrid_lip
#print axioms hybrid_compact
#print axioms strong_transfer

end ADM.Quantum.Osgood.Quadratic
