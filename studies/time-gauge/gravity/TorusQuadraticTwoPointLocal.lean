import TorusQuadraticTwoPointFactor

/-! # Local observables on any compact family of incoming states -/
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


variable (ρ : TorusQuantum.Width) (w : Window u a) (A : Finset Site)

theorem hybrid_lip (β : ScaleTT.Frame)
    (x y : ↥neutral) (h r t : ℝ) :
    hybridError ρ w A x (atPlanck β h) r t ≤ hybridError ρ w A y (atPlanck β h) r t + 2 * ‖x-y‖ := by
  let U := between (clockU (atPlanck β h) ρ w) r t
  let V := hybrid ρ w A (atPlanck β h) r t
  have he := (dist_triangle (U x) (U y) (V x)).trans (add_le_add le_rfl
    (dist_triangle (U y) (V y) (V x)))
  rw [U.isometry.dist_eq,V.isometry.dist_eq,dist_comm y x] at he
  simp only [dist_eq_norm] at he
  exact he.trans_eq (by change _ = ‖U y - V y‖ + 2 * ‖x-y‖; ring)

theorem hybrid_compact {K : Set ↥neutral} {ε : ℝ} (hK : IsCompact K)
    (he : 0 < ε) : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Pair.Matched s β →
      ∀ x ∈ K, ∀ r t, |r| ≤ a → |t| ≤ a → hybridError ρ w A x (atPlanck β h) r t < ε := by
  obtain ⟨R,_,hR,hcov⟩ := hK.finite_cover_balls (show 0 < ε/4 by positivity)
  have hf := (eventually_all_finite hR).mpr (fun x _ => approximate ρ w A x (half_pos he))
  filter_upwards [hf] with h hh β hm x hx r t hr ht
  obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (hcov hx)
  have hd := Metric.mem_ball.mp hxy
  rw [dist_eq_norm] at hd
  exact (hybrid_lip ρ w A β x y h r t).trans_lt (by linarith only [hd,hh y hy β hm r t hr ht])


theorem strong_transfer {P : End} (hp : Supported A P) (β : ScaleTT.Frame)
    (x y : ↥neutral) (r t : ℝ) :
    ‖pull (between (clockU β ρ w) r) P t t x - y‖ ≤
      ‖transport s c A r t P x - y‖ +
      ‖P‖ * hybridError ρ w A x β r t + hybridError ρ w A y β r t := by
  rw [← cancel ρ w A hp β,pull_dist,pull_dist]
  unfold hybridError
  rw [← dist_eq_norm,← dist_eq_norm]
  let U := between (clockU β ρ w) r t
  let V := hybrid ρ w A β r t
  have h := (dist_triangle (P (U x)) (P (V x)) (U y)).trans
    (add_le_add le_rfl (dist_triangle (P (V x)) (V y) (U y)))
  have h' : dist (P (U x)) (P (V x)) ≤ ‖P‖ * dist (U x) (V x) := by
    rw [dist_eq_norm,← map_sub,dist_eq_norm]
    exact P.le_opNorm _
  rw [dist_comm (V y) (U y)] at h
  exact h.trans ((add_le_add h' le_rfl).trans_eq (by dsimp [U,V]; ac_rfl))


theorem transport_compact (s c a : ℝ) (A : Finset Site) (P : End) {K : Set ↥neutral}
    (hK : IsCompact K) :
    IsCompact ((fun z : ℝ × ℝ × ↥neutral => transport s c A z.1 z.2.1 P z.2.2) ''
      (Icc (-a) a ×ˢ Icc (-a) a ×ˢ K)) :=
  (isCompact_Icc.prod (isCompact_Icc.prod hK)).image
    (transport_continuous s c A continuous_fst continuous_snd.fst continuous_snd.snd P)

variable {A}

/-- Uniformity simultaneously over both endpoints, over matched frames,
and over the stated compact set at the actual launch. -/
theorem local_limit {P : End} (hp : Supported A P) {K : Set ↥neutral}
    (hK : IsCompact K) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Pair.Matched s β →
      ∀ x ∈ K, ∀ r t, |r| ≤ a → |t| ≤ a →
      ‖pull (between (clockU (atPlanck β h) ρ w) r) P t t x - transport s c A r t P x‖ < ε := by
  let η := ε / (‖P‖ + 1)
  have hη : 0 < η := by unfold η; positivity
  let K' := (fun z : ℝ × ℝ × ↥neutral => transport s c A z.1 z.2.1 P z.2.2) ''
    (Icc (-a) a ×ˢ Icc (-a) a ×ˢ K)
  have hc : IsCompact K' := transport_compact s c a A P hK
  filter_upwards [hybrid_compact ρ w A hK hη,hybrid_compact ρ w A hc hη]
    with h h1 h2 β hm x hx r t hr ht
  let y := transport s c A r t P x
  have hy : y ∈ K' := ⟨(r,t,x),⟨abs_le.mp hr,abs_le.mp ht,hx⟩,rfl⟩
  have hb := strong_transfer ρ w A hp (atPlanck β h) x y r t
  rw [show transport s c A r t P x = y from rfl,sub_self,norm_zero,zero_add] at hb
  refine hb.trans_lt (lt_of_lt_of_eq (add_lt_add_of_le_of_lt
    (mul_le_mul_of_nonneg_left (h1 β hm x hx r t hr ht).le (norm_nonneg P))
    (h2 β hm y hy r t hr ht)) ?_)
  rw [← add_one_mul]
  exact mul_div_cancel₀ ε (by positivity : ‖P‖ + 1 ≠ 0)

#print axioms hybrid_compact
#print axioms strong_transfer
#print axioms local_limit
end ADM.Quantum.Osgood.Quadratic.TwoPoint
