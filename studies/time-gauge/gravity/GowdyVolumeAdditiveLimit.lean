import GowdyVolumeAdditiveBase

/-! # A unique locally uniform limit and its sharp finite-size error

The limit is fixed by the sequence of positive sizes alone. A change
of defect envelope or passage to an arbitrary diverging family of
positive sizes preserves that same limiting function.
-/
noncomputable section
namespace ADM.Gowdy.VolumeAdditive
open Filter Set
open scoped Topology
set_option maxHeartbeats 600000
set_option maxRecDepth 2200

def limit (S : Family) (t : ℝ) :=
  limUnder atTop (fun k : ℕ => density S (k+1) t)

def Approximates (F : Family) (f D : ℝ → ℝ) : Prop :=
  ∀ (n : ℕ) [NeZero n] {t h : ℝ}, |t| ≤ h → |F n t - f t| ≤ D h / n

variable {S : Family} {C : ℝ → ℝ} {t h : ℝ}

variable {ι : Type*} {u : Filter ι} {N : ι → ℕ} [∀ i, NeZero (N i)]

omit [∀ i, NeZero (N i)] in
theorem vanish (hN : Tendsto N u atTop) (D : ℝ) :
    Tendsto (fun i => D / (N i:ℝ)) u (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hN)

variable {F : Family} {f D : ℝ → ℝ}

theorem Approximates.uniform (a : Approximates F f D) (hN : Tendsto N u atTop) (h : ℝ) :
    TendstoUniformlyOn (fun i => F (N i)) f u (Icc (-h) h) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [(vanish hN (D h)).eventually_lt_const hε] with i hi t ht
  rw [dist_comm,Real.dist_eq]
  exact (a (N i) (abs_le.mpr ht)).trans_lt hi

theorem Approximates.locally (a : Approximates F f D) (hN : Tendsto N u atTop) :
    TendstoLocallyUniformly (fun i => F (N i)) f u := by
  apply tendstoLocallyUniformly_iff_forall_isCompact.mpr
  intro K hK
  obtain ⟨h,hh⟩ := hK.exists_bound_of_continuousOn (continuous_id (X := ℝ)).continuousOn
  refine (a.uniform hN h).mono ?_
  exact fun t ht => abs_le.mp (by simpa only [id_eq,Real.norm_eq_abs] using hh t ht)

theorem Approximates.tendsto (a : Approximates F f D) (hN : Tendsto N u atTop) (t : ℝ) :
    Tendsto (fun i => F (N i) t) u (𝓝 (f t)) :=
  (a.uniform hN |t|).tendsto_at (abs_le.mp (le_refl |t|))

theorem Near.cauchy (a : Near S C) (t : ℝ) :
    CauchySeq (fun k : ℕ => density S (k+1) t) := by
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  have h₁ := vanish (tendsto_add_atTop_nat 1) (C |t|)
  obtain ⟨k,hk⟩ := eventually_atTop.mp (h₁.eventually_lt_const (half_pos hε))
  refine ⟨k,?_⟩
  intro m hm n hn
  rw [Real.dist_eq]
  exact (a.pair (le_refl |t|) (m+1) (n+1)).trans_lt
    ((add_lt_add (hk m hm) (hk n hn)).trans_eq (add_halves _))

theorem Near.succ_limit (a : Near S C) (t : ℝ) :
    Tendsto (fun k : ℕ => density S (k+1) t) atTop (𝓝 (limit S t)) :=
  tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (a.cauchy t))

theorem Near.error (a : Near S C) (n : ℕ) [NeZero n] (ht : |t| ≤ h) :
    |S n t / n - limit S t| ≤ C h / n := by
  have h₁ := ((a.succ_limit t).const_sub (density S n t)).abs
  have h₂ := (vanish (tendsto_add_atTop_nat 1) (C h)).const_add (C h/n)
  rw [add_zero] at h₂
  exact le_of_tendsto_of_tendsto h₁ h₂ (Eventually.of_forall fun k => a.pair ht n (k+1))

theorem Near.approx (a : Near S C) : Approximates (density S) (limit S) C :=
  fun n _ _ _ ht => a.error n ht

theorem Near.uniform (a : Near S C) (hN : Tendsto N u atTop) (h : ℝ) :
    TendstoUniformlyOn (fun i t => S (N i) t / N i) (limit S) u (Icc (-h) h) :=
  a.approx.uniform hN h

theorem Near.locally (a : Near S C) (hN : Tendsto N u atTop) :
    TendstoLocallyUniformly (fun i t => S (N i) t / N i) (limit S) u :=
  a.approx.locally hN

theorem Near.tendsto (a : Near S C) (hN : Tendsto N u atTop) (t : ℝ) :
    Tendsto (fun i => S (N i) t / N i) u (𝓝 (limit S t)) :=
  a.approx.tendsto hN t

theorem Near.continuous (a : Near S C) : Continuous (limit S) :=
  (a.locally (tendsto_add_atTop_nat 1)).continuous (Eventually.of_forall fun k =>
    a.density_cont (k+1))

theorem Near.unique (a : Near S C) (b : Approximates (density S) f D) : f = limit S := by
  funext t
  exact tendsto_nhds_unique (b.tendsto (tendsto_add_atTop_nat 1) t) (a.succ_limit t)

theorem Near.exists_limit (a : Near S C) :
    ∃! f : ℝ → ℝ, Continuous f ∧ Approximates (density S) f C :=
  ⟨limit S,⟨a.continuous,a.approx⟩,fun _ hf => a.unique hf.2⟩


#print axioms limit
#print axioms Approximates
#print axioms vanish
#print axioms Approximates.uniform
#print axioms Approximates.locally
#print axioms Approximates.tendsto
#print axioms Near.cauchy
#print axioms Near.succ_limit
#print axioms Near.error
#print axioms Near.approx
#print axioms Near.uniform
#print axioms Near.locally
#print axioms Near.tendsto
#print axioms Near.continuous
#print axioms Near.unique
#print axioms Near.exists_limit
end ADM.Gowdy.VolumeAdditive
