import TorusMovingVariation

/-! # One local comparison theorem on a clock window and its double -/
noncomputable section
namespace ADM.Quantum.Motion.Moving
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusSpace Wheeler
open LatticeLift (kin)
open TorusAtlas (Atlas Gauge Ball Coord frame)
open TorusLapse (Cap)
open TorusStaticKin (lap hess correction reduce)
open Real (exp sqrt)
variable {s c a ε η δ C K : ℝ} {u : Atlas s c} {d z d' z' : Input}
  {X P B F : Tensor R} {f : R}

open TorusAtlas.Clip (Window domain)
open Strong (strength_nn)
open Osgood (phi lossLog lossLog_pos log_cost)

def Fixed (u : Atlas s c) (d z : Input) (C : ℝ) := ∀ᶠ p in 𝓝 (d,z),
  p.1.1 = p.2.1 → d-z = p.1-p.2 →
    |energy u p.1 p.2 - energy u d z| ≤
      C * travel d z p.1 p.2 * strength d z *
        (sqrt (energy u d z) + travel d z p.1 p.2 * strength d z)

theorem fixed_near (u : Atlas s c) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ p in 𝓝 (diagonal s), p.1.1 = p.2.1 → Fixed u p.1 p.2 C := by
  obtain ⟨C,hC,h⟩ := energy_step u
  obtain ⟨S,hS,ho,h₀⟩ := mem_nhds_iff.mp h
  have hn : ∀ᶠ p in 𝓝 (diagonal s), (p,p) ∈ S :=
    (continuous_id.prodMk continuous_id).continuousAt.eventually (ho.mem_nhds h₀)
  refine ⟨C,hC,?_⟩
  filter_upwards [hn] with p hp hr
  have hv : ∀ᶠ q in 𝓝 p, (p,q) ∈ S :=
    (continuous_const.prodMk continuous_id).continuousAt.eventually (ho.mem_nhds hp)
  exact hv.mono fun q hq ht he => hS (a:=(p,q)) hq hr ht he

structure LocalBounds (u : Atlas s c) (a K C : ℝ) : Prop where
  window : Window u a
  one : 1 ≤ K
  good : 0 < C
  control : ∀ d ∈ domain s a, ∀ z ∈ domain s a,
    d.1 = z.1 → Control u d z K
  free_bound : ∀ d ∈ domain s a, ∀ z ∈ domain s a,
    d.1 = z.1 → M (free d z) ≤ K * (sqrt (energy u d z) + H2 (displacement d z))
  step : ∀ d ∈ domain s a, ∀ z ∈ domain s a, d.1 = z.1 → Fixed u d z C
  upper : ∀ d ∈ domain s (2*a), ∀ z ∈ domain s (2*a),
    d.1 = z.1 → 0 ≤ energy u d z ∧ energy u d z ≤ K * strength d z ^ 2

theorem local_bounds (u : Atlas s c) :
    ∃ K C : ℝ, ∀ᶠ a in 𝓝[>] (0:ℝ), LocalBounds u a K C := by
  obtain ⟨b⟩ := TorusAtlas.gauge_exists u
  obtain ⟨A,hA,hs⟩ := stable_near b
  obtain ⟨B,_,hu⟩ := corrected_upper b
  obtain ⟨C,hC,hf⟩ := fixed_near u
  obtain ⟨r,hr,ht⟩ := Metric.mem_nhds_iff.mp (hs.and (hu.and hf))
  let K := max A B
  refine ⟨K,C,?_⟩
  have hn := gt_mem_nhds (half_pos hr)
  filter_upwards [small_windows u,mem_nhdsWithin_of_mem_nhds hn] with a hw ha
  have ha₀ := hw.1.pos
  have h₂ : 2*a < r := by linarith only [show a < r/2 from ha]
  have hb : domain s a ⊆ domain s (2*a) :=
    Metric.closedBall_subset_closedBall (by linarith only [ha₀])
  have h₁ (d : Input) (hd : d ∈ domain s (2*a)) (z : Input) (hz : z ∈ domain s (2*a)) :=
    ht (a:=(d,z)) (Metric.mem_ball.mpr (by
      rw [diagonal,Prod.dist_eq]
      exact max_lt ((Metric.mem_closedBall.mp hd).trans_lt h₂)
        ((Metric.mem_closedBall.mp hz).trans_lt h₂)))
  have hs₁ (d : Input) (hd : d ∈ domain s a) (z : Input) (hz : z ∈ domain s a)
      (hr : d.1 = z.1) : Stable b d z K :=
    ((h₁ d (hb hd) z (hb hz)).1 hr).enlarge (le_max_left _ _)
  refine ⟨hw.1,hA.trans (le_max_left _ _),hC,
    fun d hd z hz e => (hs₁ d hd z hz e).toControl,
    fun d hd z hz e => (hs₁ d hd z hz e).flat,
    fun d hd z hz e => (h₁ d (hb hd) z (hb hz)).2.2 e,?_⟩
  intro d hd z hz he
  obtain ⟨hs',hu',_⟩ := h₁ d hd z hz
  refine ⟨(hs' he).pos,?_⟩
  rw [(hs' he).eq]
  exact (le_abs_self _).trans ((hu' he).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)))

theorem LocalBounds.loss (h : LocalBounds u a K C) :
    ∃ P : ℝ, 0 ≤ P ∧ ∀ d ∈ domain s a, ∀ z ∈ domain s a, d.1 = z.1 →
      ∀ D : ℝ, 1 ≤ D → energy u d z ≤ D / exp 1 →
        strength d z * sqrt (energy u d z) ≤ P * Osgood.phi D (energy u d z) := by
  obtain ⟨P,hP,hp⟩ := strength_le_log h.window h.one h.control h.free_bound
  refine ⟨P,hP,?_⟩
  intro d hd z hz e D hD he
  have h₀ := (h.control d hd z hz e).pos
  refine (mul_le_mul_of_nonneg_right (hp d hd z hz e D _ hD h₀ le_rfl)
    (Real.sqrt_nonneg _)).trans_eq ?_
  rw [← log_cost h₀ he]
  calc
    _ = P * (sqrt (energy u d z) ^ 2 * lossLog D (energy u d z)) := by ring
    _ = _ := by rw [Real.sq_sqrt h₀]

#print axioms fixed_near
#print axioms local_bounds
#print axioms LocalBounds.loss

end ADM.Quantum.Motion.Moving
