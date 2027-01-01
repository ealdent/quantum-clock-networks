import TorusGravitonSampleDecoder

/-! # Joint calibration of a clock and a signed expansion rate -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair.Decode
open Set
open scoped Classical

variable {K L : Set (ℝ × ℝ)} {p q : ℝ × ℝ} {T b ε : ℝ} {F : ℝ × ℝ → ℝ}

/-- The second signal after weighting by the elapsed time factor. -/
def W (p : ℝ × ℝ) : ℝ := p.2 * (1 - Real.exp p.1) / (2 * Real.cosh p.1 ^ 2)

def ideal (p : ℝ × ℝ) : ℝ × ℝ := (Sample.signal p.1, W p)

def observed (T y z : ℝ) : ℝ × ℝ :=
  (y, (1 - Real.exp (-Sample.decode T y)) * z)

theorem ideal_cont : Continuous ideal := by
  refine (Sample.signal_cont.comp continuous_fst).prodMk ?_
  unfold W
  exact (continuous_snd.mul (continuous_const.sub (Real.continuous_exp.comp continuous_fst))).div
    (continuous_const.mul ((Real.continuous_cosh.comp continuous_fst).pow 2))
    (fun x => by positivity)

/-- Exactly the launch parameters collapse to a single observation. -/
theorem ideal_eq_iff : ideal p = ideal q ↔ p = q ∨ p.1 = 0 ∧ q.1 = 0 := by
  constructor
  · intro he
    have ht : p.1 = q.1 := Sample.signal_anti.injective (congrArg Prod.fst he)
    by_cases h : q.1 = 0
    · exact Or.inr ⟨ht.trans h, h⟩
    have hw : W p = W q := congrArg Prod.snd he
    have hn : 1 - Real.exp q.1 ≠ 0 :=
      sub_ne_zero.mpr fun heq => h (Real.exp_injective (heq.symm.trans Real.exp_zero.symm))
    rw [W, W, ht, div_left_inj' (by positivity)] at hw
    exact Or.inl (Prod.ext ht (mul_right_cancel₀ hn hw))
  · rintro (rfl | ⟨hp, hq⟩)
    · rfl
    simp [ideal, W, hp, hq]

/-- Fix one minimizer of the distance in the signal plane. Ties are resolved
by this choice once for all reports and accuracies. -/
def read (K : Set (ℝ × ℝ)) (T y z : ℝ) : ℝ × ℝ :=
  if h : IsCompact K ∧ K.Nonempty then
    (h.1.exists_isMinOn h.2
      (ideal_cont.dist (continuous_const (y := observed T y z))).continuousOn).choose
  else (0, 0)

theorem read_spec (hK : IsCompact K) (hne : K.Nonempty) (T y z : ℝ) :
    read K T y z ∈ K ∧ ∀ p ∈ K, dist (ideal (read K T y z)) (observed T y z) ≤
      dist (ideal p) (observed T y z) := by
  rw [read, dif_pos (And.intro hK hne)]
  have h := (hK.exists_isMinOn hne
    (ideal_cont.dist (continuous_const (y := observed T y z))).continuousOn).choose_spec
  exact ⟨h.1, fun _ hp => h.2 hp⟩

theorem read_mem (hK : IsCompact K) (hne : K.Nonempty) (T y z : ℝ) :
    read K T y z ∈ K := (read_spec hK hne T y z).1

theorem read_bound (hK : IsCompact K) (hp : p ∈ K) (T y z : ℝ) :
    dist (ideal (read K T y z)) (ideal p) ≤ 2 * dist (observed T y z) (ideal p) := by
  have hm := (read_spec hK ⟨p, hp⟩ T y z).2 p hp
  rw [dist_comm (ideal p)] at hm
  rw [two_mul]
  exact (dist_triangle _ (observed T y z) _).trans (add_le_add_right hm _)

/-- With exact raw data all remaining ambiguity is confined to launch. -/
theorem read_exact (hK : IsCompact K) (hp : p ∈ K) (ht : |p.1| ≤ T) {z : ℝ}
    (hw : (1 - Real.exp (-p.1)) * z = W p) :
    read K T (Sample.signal p.1) z = p ∨
      (read K T (Sample.signal p.1) z).1 = 0 ∧ p.1 = 0 := by
  have he : observed T (Sample.signal p.1) z = ideal p := by
    rw [observed, Sample.decode_signal ht, hw, ideal]
  have h := read_bound hK hp T (Sample.signal p.1) z
  rw [he, dist_self, mul_zero] at h
  exact ideal_eq_iff.mp (dist_eq_zero.mp (le_antisymm h dist_nonneg))

/-- The center can vary with the model and the band. Only the unperturbed
center needs a bound. The factor is evaluated at the decoded clock time. -/
theorem observed_close (T B : ℝ) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ p : ℝ × ℝ, |p.1| ≤ T → ∀ y z z0 : ℝ, |z0| ≤ B →
      |(1 - Real.exp (-p.1)) * z0 - W p| < η →
      |y - Sample.signal p.1| < η → |z - z0| < η →
      dist (observed T y z) (ideal p) < ε := by
  let g := fun x : ℝ × ℝ => (1 - Real.exp (-x.1)) * x.2
  have hg : Continuous g :=
    (continuous_const.sub (Real.continuous_exp.comp continuous_fst.neg)).mul continuous_snd
  have hc : IsCompact (Icc (-T) T ×ˢ Icc (-B) B) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨δ, hδ, hu⟩ := Metric.mem_uniformity_dist.mp
    (hc.uniformContinuousAt_of_continuousAt g (fun _ _ => hg.continuousAt)
      (Metric.dist_mem_uniformity (half_pos hε)))
  have ha := sq_pos_of_pos (Real.cosh_pos T)
  refine ⟨min (ε / 2) (min (δ / Real.cosh T ^ 2) δ), by positivity, ?_⟩
  intro p ht y z z0 hB hw hy hz
  have hd : dist (Sample.decode T y, z) (p.1, z0) < δ := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact max_lt ((Sample.decode_bound ht y).trans_lt
      ((lt_div_iff₀' ha).mp (lt_min_iff.mp (lt_min_iff.mp hy).2).1))
      (lt_min_iff.mp (lt_min_iff.mp hz).2).2
  have h₁ : dist (g (p.1, z0)) (g (Sample.decode T y, z)) < ε / 2 :=
    hu ((dist_comm _ _).trans_lt hd) ⟨abs_le.mp ht, abs_le.mp hB⟩
  have h₂ : dist (g (p.1, z0)) (W p) < ε / 2 :=
    (Real.dist_eq _ _).trans_lt (lt_min_iff.mp hw).1
  rw [observed, ideal, Prod.dist_eq]
  exact max_lt ((Real.dist_eq _ _).trans_lt ((lt_min_iff.mp hy).1.trans (half_lt_self hε)))
    ((dist_triangle_left _ _ (g (p.1, z0))).trans_lt
      ((add_lt_add h₁ h₂).trans_eq (add_halves ε)))

/-- The true parameter may be confined to a smaller compact set. The
candidate still ranges over the full set used by the decoder. -/
theorem calibrate_on (hK : IsCompact K) (hL : IsCompact L) (hsub : L ⊆ K)
    (hT : ∀ p ∈ L, |p.1| ≤ T) (hF : ContinuousOn F K)
    (hzero : ∀ p ∈ K, ∀ q ∈ L, p.1 = 0 → q.1 = 0 → F p = F q)
    (B : ℝ) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ p ∈ L, ∀ y z z0 : ℝ, |z0| ≤ B →
      |(1 - Real.exp (-p.1)) * z0 - W p| < η →
      |y - Sample.signal p.1| < η → |z - z0| < η →
      |F (read K T y z) - F p| < ε := by
  have hf : ContinuousOn (fun x => F x.1 - F x.2) (K ×ˢ L) :=
    (hF.comp continuous_fst.continuousOn (fun _ hx => hx.1)).sub
      (hF.comp continuous_snd.continuousOn (fun _ hx => hsub hx.2))
  have hc : Continuous (fun x : (ℝ × ℝ) × (ℝ × ℝ) => dist (ideal x.1) (ideal x.2)) :=
    (ideal_cont.comp continuous_fst).dist (ideal_cont.comp continuous_snd)
  obtain ⟨δ, hδ, hm⟩ := compact_modulus (hK.prod hL) hc.continuousOn hf
    (fun _ _ => dist_nonneg) (by
      rintro ⟨q, p⟩ ⟨hq, hp⟩ he
      apply sub_eq_zero.mpr
      rcases ideal_eq_iff.mp (dist_eq_zero.mp he) with heq | ⟨h, h'⟩
      · exact congrArg F heq
      · exact hzero q hq p hp h h') (ε / 2) (half_pos hε)
  obtain ⟨η, hη, hu⟩ := observed_close T B (half_pos hδ)
  refine ⟨η, hη, ?_⟩
  intro p hp y z z0 hB hw hy hz
  have hd := hu p (hT p hp) y z z0 hB hw hy hz
  have hb := (read_bound hK (hsub hp) T y z).trans_lt ((lt_div_iff₀' two_pos).mp hd)
  exact (hm (read K T y z, p) ⟨read_mem hK ⟨p, hsub hp⟩ T y z, hp⟩ hb).trans_lt
    (half_lt_self hε)

theorem calibrate (hK : IsCompact K) (hT : ∀ p ∈ K, |p.1| ≤ T) (hF : ContinuousOn F K)
    (hzero : ∀ p ∈ K, ∀ q ∈ K, p.1 = 0 → q.1 = 0 → F p = F q)
    (B : ℝ) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ p ∈ K, ∀ y z z0 : ℝ, |z0| ≤ B →
      |(1 - Real.exp (-p.1)) * z0 - W p| < η →
      |y - Sample.signal p.1| < η → |z - z0| < η →
      |F (read K T y z) - F p| < ε :=
  calibrate_on hK hK Subset.rfl hT hF hzero B hε

theorem elapsed (hK : IsCompact K) (hT : ∀ p ∈ K, |p.1| ≤ T) (B : ℝ) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ p ∈ K, ∀ y z z0 : ℝ, |z0| ≤ B →
      |(1 - Real.exp (-p.1)) * z0 - W p| < η →
      |y - Sample.signal p.1| < η → |z - z0| < η →
      |(read K T y z).1 - p.1| < ε :=
  calibrate hK hT continuous_fst.continuousOn (fun _ _ _ _ h h' => h.trans h'.symm) B hε

/-- Proper signed duration for known launch log scale s and d = H exp s. -/
theorem duration (hK : IsCompact K) (hT : ∀ p ∈ K, |p.1| ≤ T) (hd : ∀ p ∈ K, p.2 ≠ 0)
    (s B : ℝ) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ p ∈ K, ∀ y z z0 : ℝ, |z0| ≤ B →
      |(1 - Real.exp (-p.1)) * z0 - W p| < η →
      |y - Sample.signal p.1| < η → |z - z0| < η →
      |Real.exp s * (read K T y z).1 / (read K T y z).2 - Real.exp s * p.1 / p.2| < ε := by
  have hc : ContinuousOn (fun p : ℝ × ℝ => Real.exp s * p.1 / p.2) K :=
    (continuous_const.mul continuous_fst).continuousOn.div continuous_snd.continuousOn hd
  exact calibrate hK hT hc (by intro p _ q _ hp hq; simp [hp, hq]) B hε

/-- Only the true time must be away from launch. The same decoder still
searches all of K, even when K includes multiple launch rates. -/
theorem rate (hK : IsCompact K) (hT : ∀ p ∈ K, |p.1| ≤ T) (hb : 0 < b)
    (B : ℝ) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ p ∈ K, b ≤ |p.1| → ∀ y z z0 : ℝ, |z0| ≤ B →
      |(1 - Real.exp (-p.1)) * z0 - W p| < η →
      |y - Sample.signal p.1| < η → |z - z0| < η →
      |(read K T y z).2 - p.2| < ε := by
  have hc : IsCompact {p ∈ K | b ≤ |p.1|} :=
    hK.inter_right (isClosed_le continuous_const continuous_fst.abs)
  obtain ⟨η, hη, hu⟩ := calibrate_on hK hc inter_subset_left
    (fun p hp => hT p hp.1) continuous_snd.continuousOn
    (fun _ _ _ hq _ he => (abs_pos.mp (hb.trans_le hq.2) he).elim) B hε
  exact ⟨η, hη, fun p hp ht => hu p ⟨hp, ht⟩⟩

/-- For a common finite outcome law the two failure probabilities sum to
at least one whenever the open accuracy intervals are disjoint. -/
theorem same_law_bound {ι : Type*} [Fintype ι] {μ : ι → ℝ}
    (hn : ∀ i, 0 ≤ μ i) (h1 : ∑ i, μ i = 1) (D : ι → ℝ)
    {u v : ℝ} (hgap : 2 * ε ≤ |u - v|) :
    1 ≤ (∑ i ∈ Finset.univ.filter (fun i => ε ≤ |D i - u|), μ i) +
        (∑ i ∈ Finset.univ.filter (fun i => ε ≤ |D i - v|), μ i) := by
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib, ← h1]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases h : ε ≤ |D i - u|
  · rw [if_pos h]
    apply le_add_of_nonneg_right
    split
    · exact hn i
    · exact le_rfl
  have hv : ε ≤ |D i - v| := by
    have ht := abs_sub_le u (D i) v
    rw [abs_sub_comm u (D i)] at ht
    exact le_of_not_gt fun he => (hgap.trans ht).not_gt
      ((add_lt_add (lt_of_not_ge h) he).trans_eq (two_mul _).symm)
  rw [if_neg h, if_pos hv, zero_add]

/-- The experiment index and its finite alphabet may depend on accuracy.
If each experiment has one common law at launch, uniform failure below
one half at every accuracy forces the report to be constant there. -/
theorem launch_constant {A : Type*} {ι : A → Type*} [∀ a, Fintype (ι a)]
    (μ D : ∀ a, ι a → ℝ) (hn : ∀ a i, 0 ≤ μ a i) (h1 : ∀ a, ∑ i, μ a i = 1)
    (hgood : ∀ ε : ℝ, 0 < ε → ∃ a, ∀ p ∈ K, p.1 = 0 →
      (∑ i ∈ Finset.univ.filter (fun i => ε ≤ |D a i - F p|), μ a i) < 1 / 2) :
    ∀ p ∈ K, ∀ q ∈ K, p.1 = 0 → q.1 = 0 → F p = F q := by
  intro p hp q hq h h'
  by_contra hne
  obtain ⟨a, ha⟩ := hgood (|F p - F q| / 2) (half_pos (abs_pos.mpr (sub_ne_zero.mpr hne)))
  have he := same_law_bound (hn a) (h1 a) (D a)
    (show 2 * (|F p - F q| / 2) ≤ |F p - F q| by rw [two_mul, add_halves])
  exact he.not_gt ((add_lt_add (ha p hp h) (ha q hq h')).trans_eq (add_halves _))

#print axioms ideal_eq_iff
#print axioms read_spec
#print axioms read_exact
#print axioms observed_close
#print axioms calibrate
#print axioms elapsed
#print axioms duration
#print axioms rate
#print axioms same_law_bound
#print axioms launch_constant

end ADM.Quantum.Osgood.Pair.Decode
