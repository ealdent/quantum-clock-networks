import GowdyVolumeUVProductComp

/-! # Strong continuity with a local majorant on the complex overlap errors

A single summable envelope on a neighborhood controls every sufficiently
large cutoff. Individual sites need only be strongly continuous.
-/
noncomputable section
namespace ADM.Gowdy.VolumeUVProduct
open Filter
open Product (Vacuum Op Word Space Formal ket embed embed_dense embed_sum cutoff cutoff_ket
  cutoff_symm inverse ket_ext change_apply finite_site site Implements Restricted
  tendsto_of_ket cutoff_tendsto)
open scoped InnerProductSpace ComplexConjugate Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable {X : Type*} [TopologicalSpace X]

theorem uniform_tail (h : Vacuum H) {d : ℕ → ℝ} (hd : Summable d)
    (f : Word h) {ε : ℝ} (he : 0 < ε) :
    ∃ M : ℕ, ∀ m ≥ M, ∀ (U : ℕ → Op H) (hu : Admissible h U),
      (∀ i, ‖⟪h.val,U i h.val⟫_ℂ - 1‖ ≤ d i) →
      dist (cutoff h U m (ket f)) (implement h U hu (ket f)) ≤ ε := by
  obtain ⟨M,hM⟩ := finite_tail h hd f he
  refine ⟨M,fun m hm U hu hb => le_of_tendsto
    (tendsto_const_nhds.dist (implement_tendsto h U hu (ket f))) ?_⟩
  filter_upwards [eventually_ge_atTop m] with n hn
  exact (hM m hm n hn U hb).le

theorem implement_continuousAt (h : Vacuum H) (U : X → ℕ → Op H)
    (hu : ∀ t, Admissible h (U t)) (t : X) (ht : ∀ i x, ContinuousAt (fun u => U u i x) t)
    {d : ℕ → ℝ} (hd : Summable d)
    (hb : ∀ᶠ u in 𝓝 t, ∀ i, ‖⟪h.val,U u i h.val⟫_ℂ - 1‖ ≤ d i)
    (x : Space h) : ContinuousAt (fun u => implement h (U u) (hu u) x) t := by
  refine tendsto_of_ket h (fun u => implement h (U u) (hu u)) (implement h (U t) (hu t)) ?_ x
  intro f
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he : 0 < ε/3 := by positivity
  obtain ⟨m,hm⟩ := uniform_tail h hd f he
  have hcut := cutoff_tendsto (l := 𝓝 t) h U (U t) (fun i y => ht i y) m (ket f)
  filter_upwards [hb, Metric.tendsto_nhds.mp hcut (ε/3) he] with u hb' hc
  refine (dist_triangle4 _ (cutoff h (U u) m (ket f)) (cutoff h (U t) m (ket f)) _).trans_lt ?_
  rw [dist_comm _ (cutoff h (U u) m (ket f))]
  linarith only [hm m le_rfl _ (hu u) hb', hm m le_rfl _ (hu t) hb.self_of_nhds, hc]

theorem implement_continuousAt_apply (h : Vacuum H) (U : X → ℕ → Op H)
    (hu : ∀ t, Admissible h (U t)) (t : X) (ht : ∀ i x, ContinuousAt (fun u => U u i x) t)
    {d : ℕ → ℝ} (hd : Summable d)
    (hb : ∀ᶠ u in 𝓝 t, ∀ i, ‖⟪h.val,U u i h.val⟫_ℂ - 1‖ ≤ d i)
    {x : X → Space h} (hx : ContinuousAt x t) :
    ContinuousAt (fun u => implement h (U u) (hu u) (x u)) t := by
  have hy := implement_continuousAt h U hu t ht hd hb (x t)
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [Metric.tendsto_nhds.mp hx.tendsto (ε/2) (half_pos he),
    Metric.tendsto_nhds.mp hy.tendsto (ε/2) (half_pos he)] with u hx' hy'
  refine (dist_triangle _ (implement h (U u) (hu u) (x t)) _).trans_lt ?_
  rw [(implement h (U u) (hu u)).isometry.dist_eq]
  exact add_halves ε ▸ add_lt_add hx' hy'

theorem implement_continuous (h : Vacuum H) (U : X → ℕ → Op H)
    (hu : ∀ t, Admissible h (U t)) (ht : ∀ i x, Continuous (fun u => U u i x))
    (hb : ∀ t, ∃ d : ℕ → ℝ, Summable d ∧ ∀ᶠ u in 𝓝 t, ∀ i, ‖⟪h.val,U u i h.val⟫_ℂ - 1‖ ≤ d i)
    (x : Space h) : Continuous (fun u => implement h (U u) (hu u) x) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  obtain ⟨d,hd,hd'⟩ := hb t
  exact implement_continuousAt h U hu t (fun i y => (ht i y).continuousAt) hd hd' x

#print axioms uniform_tail
#print axioms implement_continuousAt
#print axioms implement_continuousAt_apply
#print axioms implement_continuous

end ADM.Gowdy.VolumeUVProduct
