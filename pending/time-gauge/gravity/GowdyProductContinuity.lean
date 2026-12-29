import GowdyProductLimit

/-! # Strong continuity from a locally summable majorant

One-site continuity is only required on vectors. A summable upper bound
for the vacuum deficits controls all sufficiently large cutoffs at once. -/
noncomputable section
namespace ADM.Gowdy.Product
open Set Filter
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 190000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {X : Type*} {l : Filter X}

theorem tendsto_of_ket (h : Vacuum H) (A : X → Op (Space h)) (B : Op (Space h))
    (ht : ∀ f : Word h, Tendsto (fun t => A t (ket f)) l (𝓝 (B (ket f)))) (x : Space h) :
    Tendsto (fun t => A t x) l (𝓝 (B x)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨a,ha⟩ := (embed_dense h).exists_dist_lt x (show 0 < ε/3 by positivity)
  have hy : Tendsto (fun t => A t (embed h a)) l (𝓝 (B (embed h a))) := by
    simp_rw [embed_sum,map_sum,map_smul]
    exact tendsto_finset_sum _ fun i _ => tendsto_const_nhds.smul (ht i)
  filter_upwards [Metric.tendsto_nhds.mp hy (ε/3) (by positivity)] with t ht'
  refine (dist_triangle4 _ (A t (embed h a)) (B (embed h a)) _).trans_lt ?_
  rw [(A t).isometry.dist_eq, B.isometry.dist_eq, dist_comm (embed h a) x]
  linarith

theorem cutoff_tendsto (h : Vacuum H) (U : X → ℕ → Op H) (V : ℕ → Op H)
    (ht : ∀ i x, Tendsto (fun t => U t i x) l (𝓝 (V i x))) (N : ℕ) (x : Space h) :
    Tendsto (fun t => cutoff h (U t) N x) l (𝓝 (cutoff h V N x)) := by
  refine tendsto_of_ket h (fun t => cutoff h (U t) N) (cutoff h V N) ?_ x
  intro f
  let R := max N (level f)
  let a := fun W : ℕ → Op H => change (Finset.range N) W f
  have ha (W : ℕ → Op H) (i : ℕ) (hi : R ≤ i) : (a W).val i = h.val := by
    have hn : i ∉ Finset.range N := fun e =>
      (not_lt.mpr ((le_max_left _ _).trans hi)) (Finset.mem_range.mp e)
    rw [show (a W).val i = _ from change_apply _ _ _ _,if_neg hn]
    exact after_level f i ((le_max_right _ _).trans hi)
  have hv (i : ℕ) : Tendsto (fun t => (a (U t)).val i) l (𝓝 ((a V).val i)) := by
    by_cases hi : i ∈ Finset.range N
    · simpa only [a, change_apply, if_pos hi] using ht i (f.val i)
    · simp only [a,change_apply,if_neg hi]
      exact tendsto_const_nhds
  have he (W : ℕ → Op H) :
      ⟪cutoff h W N (ket f), cutoff h V N (ket f)⟫_ℂ =
        ∏ i ∈ Finset.range R, ⟪(a W).val i,(a V).val i⟫_ℂ := by
    rw [cutoff_ket,cutoff_ket]
    exact inner_ket _ _ (ha W) (ha V)
  have hi : Tendsto (fun t => ⟪cutoff h (U t) N (ket f),cutoff h V N (ket f)⟫_ℂ) l
      (𝓝 ⟪cutoff h V N (ket f),cutoff h V N (ket f)⟫_ℂ) := by
    simp_rw [he]
    exact tendsto_finset_prod _ fun i _ => (hv i).inner tendsto_const_nhds
  have hd : Tendsto (fun t => dist (cutoff h (U t) N (ket f)) (cutoff h V N (ket f))^2) l
      (𝓝 (dist (cutoff h V N (ket f)) (cutoff h V N (ket f))^2)) := by
    simp only [dist_eq_norm,norm_sub_sq (𝕜 := ℂ),LinearIsometryEquiv.norm_map]
    exact (tendsto_const_nhds.sub
      (tendsto_const_nhds.mul (Complex.continuous_re.continuousAt.tendsto.comp hi))).add
        tendsto_const_nhds
  apply tendsto_iff_dist_tendsto_zero.mpr
  simpa only [Real.sqrt_sq dist_nonneg,dist_self,Real.sqrt_sq (le_refl (0:ℝ))] using hd.sqrt

theorem uniform_tail (h : Vacuum H) {d : ℕ → ℝ} (hd : Summable d)
    (f : Word h) {ε : ℝ} (he : 0 < ε) :
    ∃ m : ℕ, ∀ (U : ℕ → Op H) (hu : Restricted h U), (∀ i, deficit h U i ≤ d i) →
      dist (cutoff h U m (ket f)) (implement h U hu (ket f)) ≤ ε := by
  let a := fun i => 2 * ‖ket f‖^2 * d i
  have hs : Summable a := hd.mul_left _
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hs.hasSum.tendsto_sum_nat.cauchySeq
    (ε^2) (by positivity)
  let m := max N (level f)
  have hm : N ≤ m := le_max_left _ _
  have hf (i : ℕ) (hi : m ≤ i) := after_level f i ((le_max_right _ _).trans hi)
  refine ⟨m,fun U hu hb => le_of_tendsto
    (tendsto_const_nhds.dist (implement_tendsto h U hu (ket f))) ?_⟩
  filter_upwards [eventually_ge_atTop m] with n hn
  have hh := hN n (hm.trans hn) m hm
  rw [Real.dist_eq, ← Finset.sum_Ico_eq_sub _ hn] at hh
  have hl : ∑ i ∈ Finset.Ico m n, a i ≤ ε^2 := (le_abs_self _).trans hh.le
  simp only [a,← Finset.mul_sum] at hl
  apply (sq_le_sq₀ dist_nonneg he.le).mp
  exact (hu.dist_bound f hf hn).trans ((mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i _ => hb i) (by positivity)).trans hl)

theorem implement_continuousAt [TopologicalSpace X] (h : Vacuum H) (U : X → ℕ → Op H)
    (hu : ∀ t, Restricted h (U t)) (t : X) (ht : ∀ i x, ContinuousAt (fun u => U u i x) t)
    {d : ℕ → ℝ} (hd : Summable d) (hb : ∀ᶠ u in 𝓝 t, ∀ i, deficit h (U u) i ≤ d i)
    (x : Space h) : ContinuousAt (fun u => implement h (U u) (hu u) x) t := by
  refine tendsto_of_ket h (fun u => implement h (U u) (hu u)) (implement h (U t) (hu t)) ?_ x
  intro f
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he : 0 < ε/3 := by positivity
  obtain ⟨m,hm⟩ := uniform_tail h hd f he
  have hcut := cutoff_tendsto (l := 𝓝 t) h U (U t) (fun i y => ht i y) m (ket f)
  filter_upwards [hb,Metric.tendsto_nhds.mp hcut (ε/3) he] with u hb' hc
  refine (dist_triangle4 _ (cutoff h (U u) m (ket f)) (cutoff h (U t) m (ket f)) _).trans_lt ?_
  rw [dist_comm _ (cutoff h (U u) m (ket f))]
  linarith only [hm _ (hu u) hb',hm _ (hu t) hb.self_of_nhds,hc]

theorem implement_continuous [TopologicalSpace X] (h : Vacuum H) (U : X → ℕ → Op H)
    (hu : ∀ t, Restricted h (U t)) (ht : ∀ i x, Continuous (fun u => U u i x))
    (hb : ∀ t, ∃ d : ℕ → ℝ, Summable d ∧ ∀ᶠ u in 𝓝 t, ∀ i, deficit h (U u) i ≤ d i)
    (x : Space h) : Continuous (fun u => implement h (U u) (hu u) x) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  obtain ⟨d,hd,hd'⟩ := hb t
  exact implement_continuousAt h U hu t (fun i y => (ht i y).continuousAt) hd hd' x

#print axioms cutoff_tendsto
#print axioms uniform_tail
#print axioms implement_continuousAt
#print axioms implement_continuous
end ADM.Gowdy.Product
