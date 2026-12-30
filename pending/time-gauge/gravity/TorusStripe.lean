import TorusStripeGrowth
import TorusStripeReading
import TorusStripeTranslate
import TorusStripeSpatial
import TorusNoether

/-! # Exact stripe data and the signatures forced on a smooth development -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Stripe
open TorusSpace Filter Set Finset
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1300000
variable {s H p : ℝ} {u : Atlas s (-4*H)} {d : State} {z : Q}

open Spacetime (leaf Leaf Axis path riemann start)
open Homogeneous (ADMAt)
open Helix (constField eval_constField)
variable {γ : ℝ → State} {τ : ℝ} {b : Gauge u} {F : ℝ → Leaf}

open Noether (HamiltonOn)

/-- The free data can be made arbitrarily close to the homogeneous datum.
The shift and the correction are the ones returned by the full atlas. -/
theorem stripe_near (u : Atlas s (-4*H)) :
    ∀ᶠ p in 𝓝[≠] (0:ℝ), p ≠ 0 ∧ SmallWave p ∧ Ball s u.t (data s H p) ∧
      LatticeExact.Vacuum (-4*H) (u.z (data s H p)) (u.W (data s H p)) ∧
      u.P (data s H p) = trial s H p ∧ u.Z (data s H p) = correction s H p ∧
      ∀ b : Gauge u, b.N (data s H p) = lapse H p ∧
        b.shift (data s H p) = shift p ∧ b.shift (data s H p) ≠ 0 ∧
        (∀ i, avg (b.shift (data s H p) i) = 0) ∧
        b.speed (data s H p) = frame (rate p) ∧
        0 < avg (b.metric (data s H p) 0 0 - (2:ℝ) • u.q (data s H p) 0 0) ∧
        eval 0 (leaf b (data s H p)).S ≠ eval node (leaf b (data s H p)).S := by
  filter_upwards [self_mem_nhdsWithin,small_near.filter_mono nhdsWithin_le_nhds,
    (data_near u).filter_mono nhdsWithin_le_nhds] with p hn hp hd
  refine ⟨hn,hp,hd,vacuum hd,momentum hd hp,corrected hd hp,fun b => ?_⟩
  have he := gauge hd hp b
  exact ⟨he.1,he.2,shift_nonzero hd hp b hn,by rw [he.2]; exact shift_mean p,
    speed hd hp b,homogeneous hd hp b hn,trace_gap hd hp b hn⟩

variable {U : Set ℝ} (h : HamiltonOn u γ U) (ho : IsOpen U)
    (hc : IsPreconnected U) (hs : ContDiffOn ℝ ∞ γ U) (h0 : 0 ∈ U)
    (hi : γ 0 = data s H p)

include h ho hc hs h0 hi

/-- All metric and momentum equations, with no independent constraint hypothesis. -/
theorem development (b : Gauge u) {t : ℝ} (ht : t ∈ U) : ADMAt b γ t := by
  have hd := (h 0 h0).1
  refine h.adm b ho hc hs (subset_closure h0) hd (hs.continuousOn 0 h0) ?_ ht
  rw [hi] at hd ⊢
  exact vacuum hd

/-- Full Einstein equation and a change in the sign of the spacetime Weyl
contraction already on the initial slice. -/
theorem einstein_stripe (hp : SmallWave p) (hne : p ≠ 0) (b : Gauge u) :
    (∀ t ∈ U, ∀ x v w, Spacetime.Geometry.ricci b γ t x v w =
      3*H^2 * Homogeneous.line b (γ t) x v w) ∧
    scalar4 b γ 0 node < 0 ∧ 0 < scalar4 b γ 0 0 := by
  have e (t : ℝ) (ht : t ∈ U) : ∀ᶠ r in 𝓝 t, ADMAt b γ r := by
    filter_upwards [ho.mem_nhds ht] with r hr
    exact development h ho hc hs h0 hi b hr
  refine ⟨?_,spacetime_gap (e 0 h0) hi hp hne⟩
  intro t ht x v w
  rw [Spacetime.Geometry.einstein (e t ht),show 3*(-4*H)^2/16 = 3*H^2 by ring]

/-- Every such trajectory develops spatially varying intrinsic curvature
and carries a strictly increasing local curvature clock through zero. -/
theorem curvature_clock (hp : SmallWave p) (hne : p ≠ 0) :
    (∀ᶠ t in 𝓝[≠] (0:ℝ), eval node (curvature (u.z (γ t))) <
      eval 0 (curvature (u.z (γ t)))) ∧
    reading u (γ 0) = 0 ∧
    HasDerivAt (fun r => reading u (γ r)) (H^2 * Real.exp s * factor p * p^2) 0 ∧
    ∃ ε > (0:ℝ), Ioo (-ε) ε ⊆ U ∧ StrictMonoOn (fun r => reading u (γ r)) (Ioo (-ε) ε) := by
  obtain ⟨b⟩ := gauge_exists u
  have hadm := development h ho hc hs h0 hi b h0
  have near : ∀ᶠ t in 𝓝 (0:ℝ), ContDiffAt ℝ ∞ γ t := by
    filter_upwards [ho.mem_nhds h0] with t ht
    exact hs.contDiffAt (ho.mem_nhds ht)
  refine ⟨forces_intrinsic hadm hi hp hne,?_,reading_rate hadm hi hp near.self_of_nhds,?_⟩
  · have hd := hadm.inside
    rw [hi] at hd ⊢
    exact reading_zero hd
  obtain ⟨ε,hε,hread⟩ := reading_clock hadm hi hp hne near
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp (inter_mem (ho.mem_nhds h0)
    (isOpen_Ioo.mem_nhds (show (0:ℝ) ∈ Ioo (-ε) ε from ⟨neg_lt_zero.mpr hε,hε⟩)))
  rw [Real.ball_eq_Ioo,zero_sub,zero_add] at hsub
  exact ⟨δ,hδ,fun _ ht => (hsub ht).1,hread.mono (fun _ ht => (hsub ht).2)⟩

#print axioms stripe_near
#print axioms development
#print axioms einstein_stripe
#print axioms curvature_clock

/-- Nearby distinct clock readings cannot be representatives of one spatial
gauge orbit, even through paths leaving the nonlinear atlas. -/
theorem separates (hp : SmallWave p) (hne : p ≠ 0) :
    ∃ ε > (0:ℝ), Ioo (-ε) ε ⊆ U ∧
      ∀ r ∈ Ioo (-ε) ε, ∀ t ∈ Ioo (-ε) ε,
        ((∃ a : Point, u.q (γ r) = LatticeChart.shifted a (u.q (γ t)) ∧
          (u.W (γ r)).P = LatticeChart.shifted a (u.W (γ t)).P) ∨
         (∃ (Z : ℝ → Q) (P : ℝ → Tensor R) (X : ℝ → Vec R),
           SpatialPath Z P X 0 1 ∧
           (g (Z 0)).q = u.q (γ r) ∧ P 0 = (u.W (γ r)).P ∧
           (g (Z 1)).q = u.q (γ t) ∧ P 1 = (u.W (γ t)).P)) → r = t := by
  obtain ⟨ε,hε,hsub,hm⟩ := (curvature_clock h ho hc hs h0 hi hp hne).2.2.2
  refine ⟨ε,hε,hsub,fun r hr t ht e => hm.injOn hr ht ?_⟩
  rcases e with ⟨a,hq,hP⟩ | ⟨Z,P,X,hX,hq,hP,hq',hP'⟩
  · exact reading_shift hq hP
  · exact (reading_endpoint u hq hP).trans
      ((congrArg (H * ·) (spatial_constant zero_le_one hX)).trans (reading_endpoint u hq' hP').symm)

#print axioms separates

end ADM.Quantum.TorusAtlas.Stripe
