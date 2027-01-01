import SliceMultiVacuumMetric
import SliceMultiWitness

/-! # A finite off-shell bracket test on two expanding vacuum spacetimes -/
noncomputable section
namespace ADM.Slice.Multi
open Pair Sample Filter Set
open Sample.Binary (inclined inclined_good site weights)
open scoped ContDiff Topology
open Quantum.TorusAtlas (Atlas Gauge)
open Quantum.Motion (Launch)
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1600000

/-- With event fixed, all sufficiently small changes of slope can be reached
by a straight path of admissible one-site affine germs. -/
theorem nearby_tilts (f : Frame) {z : Jet} (hz : z ∈ f.dom) :
    ∀ᶠ L in 𝓝 z.2, Connected f site (inclined z) (inclined (z.1,L)) := by
  have hu : ∀ᶠ L in 𝓝 z.2, (z.1,L) ∈ f.dom :=
    (continuousAt_const.prodMk_nhds continuousAt_id).eventually (f.isOpen.eventually_mem hz)
  obtain ⟨d,hd,he⟩ := Metric.eventually_nhds_iff.mp hu
  filter_upwards [Metric.ball_mem_nhds _ hd] with L hL
  let Y : ℝ → Surface := fun r => inclined (z.1,(1-r) • z.2 + r • L)
  have hy : ContDiff ℝ ∞ (Function.uncurry Y) := by
    unfold Function.uncurry Y inclined
    fun_prop
  apply Relation.EqvGen.rel
  refine ⟨Y,0,1,by simp [Y],by simp [Y],?_⟩
  intro r hr
  rw [uIcc_of_le zero_le_one] at hr
  refine ⟨fun _ _ => Eventually.of_forall fun _ => hy.contDiffAt,inclined_good ?_⟩
  apply he
  exact convex_ball z.2 d (Metric.mem_ball_self hd) hL (sub_nonneg.mpr hr.2) hr.1
    (sub_add_cancel _ _)

theorem inclined_horizontal (t : ℝ) : inclined (jet (horizontal t) 0) = horizontal t := by
  funext x
  change horizontal t 0 + fderiv ℝ (horizontal t) 0 x = horizontal t x
  rw [horizontal_space]
  simp [horizontal_apply]

variable {s c a p₁ T₁ ε₁ p₂ T₂ ε₂ t : ℝ} {u : Atlas s c} {j : Fin 5}
  {γ₁ γ₂ : ℝ → Quantum.TorusAtlas.State}
  (q₁ : Launch u a j p₁ T₁ ε₁ γ₁) (q₂ : Launch u a j p₂ T₂ ε₂ γ₂)
  (b : Gauge u) (i₀ : Bool) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  (Q : Op E) {h : ℝ}

/-- Arbitrarily close to any noninitial horizontal slice, a fixed fiber
vector detecting the idempotence defect gives a bracket witness on a
surface connected to the initial slice. The test itself is off shell. -/
theorem vacuum_witness (hs : Distinct.Separated q₁ q₂) (hh : h ≠ 0)
    {ψ : E} (hψ : (Q-Q*Q) ψ ≠ 0) (hn : t ≠ 0) (ht : |t| ≤ min T₁ T₂) :
    ∃ᶠ L in 𝓝 (jet (horizontal t) 0).2,
      ((t,0),L) ∈ common (vacuum q₁ q₂ b) ∧
      Connected (chart (vacuum q₁ q₂ b) i₀) site (horizontal 0) (inclined ((t,0),L)) ∧
      ∃ i, Witness (vacuum q₁ q₂ b) i₀ Q h ψ ((t,0),L) i := by
  have hz := horizontal_mem q₁ q₂ b ht 0
  have hw := metric_witness (vacuum q₁ q₂ b) i₀ Q hh hψ hz
    (metric_ne_both q₁ q₂ b b hs 0 0 hn ht)
  have htilt := nearby_tilts (chart (vacuum q₁ q₂ b) i₀) hz
  rw [inclined_horizontal] at htilt
  have hc := horizontal_connected q₁ q₂ b i₀
    (show |(0:ℝ)| ≤ min T₁ T₂ by rw [abs_zero]; exact (abs_nonneg t).trans ht) ht site
  intro hbad
  apply hw
  filter_upwards [hbad,htilt] with L hl hL
  exact fun h => hl ⟨h.1,Relation.EqvGen.trans _ _ _ hc hL,h.2⟩

theorem vacuum_failure (hs : Distinct.Separated q₁ q₂) (hh : h ≠ 0) (hq : Q-Q*Q ≠ 0) :
    ∃ i : Fin 3,
      let J := gen (vacuum q₁ q₂ b) i₀ (weights Q) h (regular_one site) (regular_zero site)
      let K := gen (vacuum q₁ q₂ b) i₀ (weights Q) h (regular_pulse site (i,false)) (regular_zero site)
      J*K-K*J ≠ raised (vacuum q₁ q₂ b) i₀ (weights Q) h (regular_one site) (regular_zero site)
        (regular_pulse site (i,false)) (regular_zero site) := by
  have ht : 0 < min T₁ T₂ := lt_min q₁.duration q₂.duration
  have hm : |min T₁ T₂| ≤ min T₁ T₂ := (abs_of_pos ht).le
  exact metric_failure (vacuum q₁ q₂ b) i₀ Q hh hq
    (horizontal_mem q₁ q₂ b hm 0) (metric_ne q₁ q₂ b hs 0 ht le_rfl)

/-- Exact closure on just the three specified one-site tests characterizes
idempotence. Self-adjointness is not used in this algebraic criterion. -/
theorem vacuum_iff (hs : Distinct.Separated q₁ q₂) (hh : h ≠ 0) :
    (∀ i : Fin 3,
      let J := gen (vacuum q₁ q₂ b) i₀ (weights Q) h (regular_one site) (regular_zero site)
      let K := gen (vacuum q₁ q₂ b) i₀ (weights Q) h (regular_pulse site (i,false)) (regular_zero site)
      J*K-K*J = raised (vacuum q₁ q₂ b) i₀ (weights Q) h (regular_one site) (regular_zero site)
        (regular_pulse site (i,false)) (regular_zero site)) ↔ Q*Q = Q := by
  constructor
  · intro ht
    by_contra hq
    obtain ⟨i,hi⟩ := vacuum_failure q₁ q₂ b i₀ Q hs hh (sub_ne_zero.mpr (Ne.symm hq))
    exact hi (ht i)
  · intro hq i
    exact projective _ _ _ _ _ _ _ _ hq

#print axioms nearby_tilts
#print axioms vacuum_witness
#print axioms vacuum_failure
#print axioms vacuum_iff
end ADM.Slice.Multi
