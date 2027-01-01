import Packet
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/- Wave functions that change with the size of the universe, and the kinetic
   energy of the waves. -/
namespace Paths
open Filter Topology MeasureTheory Packet

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

omit [InnerProductSpace ℂ V] in
theorem bounded {f : Shape n → V} {C : Set (Shape n)} (hC : IsCompact C) (z : ∀ x, x ∉ C → f x = 0) : HasCompactSupport f :=
  HasCompactSupport.intro hC z

omit [InnerProductSpace ℂ V] in
/-- Near a size s₀ a wave function that changes continuously stays close to
    itself, for all amplitudes at once. -/
theorem even {g : ℝ → Shape n → V} {s₀ δ : ℝ} (δ0 : 0 < δ) {C : Set (Shape n)} (hC : IsCompact C)
    (cg : ContinuousOn (fun p : ℝ × Shape n => g p.1 p.2) (Set.Icc (s₀ - δ) (s₀ + δ) ×ˢ Set.univ))
    (zg : ∀ s ∈ Set.Icc (s₀ - δ) (s₀ + δ), ∀ x, x ∉ C → g s x = 0) {ε : ℝ} (ε0 : 0 < ε) :
    ∃ η, 0 < η ∧ η ≤ δ ∧ ∀ s, |s - s₀| < η → ∀ x, ‖g s x - g s₀ x‖ ≤ ε := by
  have K : IsCompact (Set.Icc (s₀ - δ) (s₀ + δ) ×ˢ C) := isCompact_Icc.prod hC
  have u := K.uniformContinuousOn_of_continuous (cg.mono (Set.prod_mono le_rfl (Set.subset_univ C)))
  obtain ⟨η, η0, h⟩ := Metric.uniformContinuousOn_iff.mp u ε ε0
  have m0 : s₀ ∈ Set.Icc (s₀ - δ) (s₀ + δ) := ⟨by linarith, by linarith⟩
  refine ⟨min η δ, lt_min η0 δ0, min_le_right _ _, fun s hs x => ?_⟩
  have ms : s ∈ Set.Icc (s₀ - δ) (s₀ + δ) := by
    have := abs_lt.mp (hs.trans_le (min_le_right _ _)); exact ⟨by linarith, by linarith⟩
  by_cases hx : x ∈ C
  · have := h (s, x) ⟨ms, hx⟩ (s₀, x) ⟨m0, hx⟩ (by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]; exact hs.trans_le (min_le_left _ _))
    rw [dist_eq_norm] at this
    exact this.le
  · rw [zg s ms x hx, zg s₀ m0 x hx, sub_zero, norm_zero]; exact ε0.le

/-- At a fixed size it is a state. -/
theorem at_size {g : ℝ → Shape n → V} {s₀ δ : ℝ} {C : Set (Shape n)} (hC : IsCompact C)
    (cg : ContinuousOn (fun p : ℝ × Shape n => g p.1 p.2) (Set.Icc (s₀ - δ) (s₀ + δ) ×ˢ Set.univ))
    (zg : ∀ s ∈ Set.Icc (s₀ - δ) (s₀ + δ), ∀ x, x ∉ C → g s x = 0) {s : ℝ} (hs : s ∈ Set.Icc (s₀ - δ) (s₀ + δ)) (x : Shape n) : pack (g s) x = g s x := by
  refine pack_at ?_ (bounded hC (zg s hs)) x
  rw [← continuousOn_univ]
  exact cg.comp (f := fun x : Shape n => (s, x)) (by fun_prop) fun x _ => ⟨hs, trivial⟩

/-- **The state changes continuously.** -/
theorem flows {g : ℝ → Shape n → V} {s₀ δ : ℝ} (δ0 : 0 < δ) {C : Set (Shape n)} (hC : IsCompact C)
    (cg : ContinuousOn (fun p : ℝ × Shape n => g p.1 p.2) (Set.Icc (s₀ - δ) (s₀ + δ) ×ˢ Set.univ))
    (zg : ∀ s ∈ Set.Icc (s₀ - δ) (s₀ + δ), ∀ x, x ∉ C → g s x = 0) : ContinuousAt (fun s => pack (g s)) s₀ := by
  have m0 : s₀ ∈ Set.Icc (s₀ - δ) (s₀ + δ) := ⟨by linarith, by linarith⟩
  rw [Metric.continuousAt_iff]
  intro c c0
  have v0 := Real.sqrt_nonneg (volume.real C)
  obtain ⟨η, η0, ηδ, h⟩ := even δ0 hC cg zg (ε := c / (2 * (Real.sqrt (volume.real C) + 1))) (by positivity)
  refine ⟨η, η0, fun {s} hs => ?_⟩
  rw [Real.dist_eq] at hs
  have ms : s ∈ Set.Icc (s₀ - δ) (s₀ + δ) := by have := abs_lt.mp (hs.trans_le ηδ); exact ⟨by linarith, by linarith⟩
  rw [dist_eq_norm]
  have b := norm_small (f := pack (g s) - pack (g s₀)) hC (ε := c / (2 * (Real.sqrt (volume.real C) + 1))) (by positivity)
    (fun x => by rw [sub_at, at_size hC cg zg ms, at_size hC cg zg m0]; exact h s hs x)
    fun x hx => by rw [sub_at, at_size hC cg zg ms, at_size hC cg zg m0, zg s ms x hx, zg s₀ m0 x hx, sub_zero]
  refine b.trans_lt ?_
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  nlinarith

/-- **The state has the rate that its wave function has at each amplitude.** -/
theorem moves {f g : ℝ → Shape n → V} {s₀ δ : ℝ} (δ0 : 0 < δ) {C : Set (Shape n)} (hC : IsCompact C)
    (cf : ContinuousOn (fun p : ℝ × Shape n => f p.1 p.2) (Set.Icc (s₀ - δ) (s₀ + δ) ×ˢ Set.univ))
    (cg : ContinuousOn (fun p : ℝ × Shape n => g p.1 p.2) (Set.Icc (s₀ - δ) (s₀ + δ) ×ˢ Set.univ))
    (zf : ∀ s ∈ Set.Icc (s₀ - δ) (s₀ + δ), ∀ x, x ∉ C → f s x = 0) (zg : ∀ s ∈ Set.Icc (s₀ - δ) (s₀ + δ), ∀ x, x ∉ C → g s x = 0)
    (d : ∀ s ∈ Set.Icc (s₀ - δ) (s₀ + δ), ∀ x, HasDerivAt (fun s => f s x) (g s x) s) : HasDerivAt (fun s => pack (f s)) (pack (g s₀)) s₀ := by
  have m0 : s₀ ∈ Set.Icc (s₀ - δ) (s₀ + δ) := ⟨by linarith, by linarith⟩
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c c0
  have v0 := Real.sqrt_nonneg (volume.real C)
  obtain ⟨η, η0, ηδ, h⟩ := even δ0 hC cg zg (ε := c / (Real.sqrt (volume.real C) + 1)) (by positivity)
  filter_upwards [Metric.ball_mem_nhds s₀ η0] with s hs
  rw [Metric.mem_ball, Real.dist_eq] at hs
  have ms : s ∈ Set.Icc (s₀ - δ) (s₀ + δ) := by have := abs_lt.mp (hs.trans_le ηδ); exact ⟨by linarith, by linarith⟩
  have seg : ∀ x, ‖f s x - f s₀ x - ((s - s₀ : ℝ) : ℂ) • g s₀ x‖ ≤ c / (Real.sqrt (volume.real C) + 1) * |s - s₀| := fun x => by
    have dk : ∀ t ∈ Metric.ball s₀ η, HasDerivWithinAt (fun t => f t x - ((t : ℝ) : ℂ) • g s₀ x) (g t x - g s₀ x) (Metric.ball s₀ η) t := fun t ht => by
      rw [Metric.mem_ball, Real.dist_eq] at ht
      have mt : t ∈ Set.Icc (s₀ - δ) (s₀ + δ) := by have := abs_lt.mp (ht.trans_le ηδ); exact ⟨by linarith, by linarith⟩
      have e : HasDerivAt (fun t : ℝ => ((t : ℝ) : ℂ) • g s₀ x) (g s₀ x) t := by
        simpa using ((hasDerivAt_id t).ofReal_comp).smul_const (g s₀ x)
      exact ((d t mt x).sub e).hasDerivWithinAt
    have := (convex_ball s₀ η).norm_image_sub_le_of_norm_hasDerivWithin_le dk (fun t ht => by
      rw [Metric.mem_ball, Real.dist_eq] at ht; exact h t ht x) (Metric.mem_ball_self η0) (by rwa [Metric.mem_ball, Real.dist_eq])
    rw [Real.norm_eq_abs] at this
    refine (le_of_eq ?_).trans this
    congr 1
    push_cast
    module
  have b := norm_small (f := pack (f s) - pack (f s₀) - ((s - s₀ : ℝ) : ℂ) • pack (g s₀)) hC (ε := c / (Real.sqrt (volume.real C) + 1) * |s - s₀|) (by positivity)
    (fun x => by rw [sub_at, sub_at, smul_at, at_size hC cf zf ms, at_size hC cf zf m0, at_size hC cg zg m0]; exact seg x)
    fun x hx => by rw [sub_at, sub_at, smul_at, at_size hC cf zf ms, at_size hC cf zf m0, at_size hC cg zg m0, zf s ms x hx, zf s₀ m0 x hx, zg s₀ m0 x hx]; simp
  rw [Real.norm_eq_abs]
  refine b.trans ?_
  have : c / (Real.sqrt (volume.real C) + 1) * |s - s₀| * Real.sqrt (volume.real C) = c * |s - s₀| * (Real.sqrt (volume.real C) / (Real.sqrt (volume.real C) + 1)) := by ring
  rw [this]
  exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr (by linarith))

/-! ## The kinetic energy -/

/-- The rate of change in the direction e. -/
noncomputable def dir (e : Shape n) (f : Shape n → V) (x : Shape n) : V := fderiv ℝ f x e

theorem dir_cont {f : Shape n → V} (h : ContDiff ℝ 1 f) (e : Shape n) : Continuous (dir e f) :=
  (h.continuous_fderiv le_rfl).clm_apply continuous_const

theorem dir_bounded {f : Shape n → V} (h : HasCompactSupport f) (e : Shape n) : HasCompactSupport (dir e f) := h.fderiv_apply ℝ e

/-- A shifted wave function changes at the rate `dir`. -/
theorem shifts {f : Shape n → V} (h : ContDiff ℝ 1 f) (c : HasCompactSupport f) (e : Shape n) : HasDerivAt (fun t : ℝ => pack fun x => f (x + t • e)) (pack (dir e f)) 0 := by
  let C := (fun p : ℝ × Shape n => p.2 - p.1 • e) '' (Set.Icc (0 - 1) (0 + 1) ×ˢ tsupport f)
  have hC : IsCompact C := (isCompact_Icc.prod c).image (by fun_prop)
  have out : ∀ s ∈ Set.Icc (0 - 1 : ℝ) (0 + 1), ∀ x, x ∉ C → x + s • e ∉ tsupport f := fun s hs x hx m => hx ⟨(s, x + s • e), ⟨hs, m⟩, by simp⟩
  have := moves (f := fun t x => f (x + t • e)) (g := fun t x => dir e f (x + t • e)) (s₀ := 0) one_pos hC
    (h.continuous.comp (by fun_prop : Continuous fun p : ℝ × Shape n => p.2 + p.1 • e)).continuousOn ((dir_cont h e).comp (by fun_prop : Continuous fun p : ℝ × Shape n => p.2 + p.1 • e)).continuousOn
    (fun s hs x hx => image_eq_zero_of_notMem_tsupport (out s hs x hx))
    (fun s hs x hx => by
      have z : fderiv ℝ f (x + s • e) = 0 := by
        have := (tsupport_fderiv_subset ℝ (f := f)).trans le_rfl
        exact image_eq_zero_of_notMem_tsupport fun m => out s hs x hx (this m)
      show fderiv ℝ f (x + s • e) e = 0
      rw [z]; rfl)
    fun s _ x => by
      have a : HasDerivAt (fun t : ℝ => x + t • e) e s := by simpa using ((hasDerivAt_id s).smul_const e).const_add x
      exact ((h.differentiable le_rfl (x + s • e)).hasFDerivAt.comp_hasDerivAt s a)
  simpa using this

/-- **Integration by parts**, from the fact that a shift changes no integral. -/
theorem parts {f g : Shape n → V} (hf : ContDiff ℝ 1 f) (cf : HasCompactSupport f) (hg : ContDiff ℝ 1 g) (cg : HasCompactSupport g) (e : Shape n) :
    inner ℂ (pack f) (pack (dir e g)) = -inner ℂ (pack (dir e f)) (pack g) := by
  have d1 := (hasDerivAt_const (0 : ℝ) (pack f)).inner ℂ (shifts hg cg e)
  have d2 := (shifts hf cf (-e)).inner ℂ (hasDerivAt_const (0 : ℝ) (pack g))
  have shift : ∀ {f : Shape n → V}, ContDiff ℝ 1 f → HasCompactSupport f → ∀ (y x : Shape n), pack (fun x => f (x + y)) x = f (x + y) := fun {f} h c y x =>
    pack_at (h.continuous.comp (continuous_id.add continuous_const)) (c.comp_homeomorph (Homeomorph.addRight y)) x
  have same : (fun t : ℝ => inner ℂ (pack f) (pack fun x => g (x + t • e))) = fun t : ℝ => inner ℂ (pack fun x => f (x + t • -e)) (pack g) := by
    funext t
    rw [inner_is, inner_is, ← integral_add_right_eq_self (μ := volume) (fun x => inner ℂ (pack (fun x => f (x + t • -e)) x) (pack g x)) (t • e)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    rw [shift hf cf, shift hg cg, pack_at hf.continuous cf, pack_at hg.continuous cg]
    congr 2; simp
  rw [same] at d1
  have u := d1.unique d2
  have neg : pack (dir (-e) f) = -pack (dir e f) := by
    ext x
    have a : ∀ x, dir (-e) f x = -dir e f x := fun x => by simp [dir]
    rw [neg_at, pack_at (dir_cont hf _) (dir_bounded cf _), pack_at (dir_cont hf _) (dir_bounded cf _), a]
  simp only [zero_smul, add_zero, inner_zero_left, inner_zero_right, zero_add] at u
  rw [u, neg, inner_neg_left]

/-- The direction of the wave j. -/
noncomputable def axis (j : Fin n) : Shape n := EuclideanSpace.single j 1

/-- The kinetic energy of the waves, up to a constant. -/
noncomputable def kin (f : Shape n → V) (x : Shape n) : V := -∑ j, dir (axis j) (dir (axis j) f) x

theorem dir_smooth {f : Shape n → V} (h : ContDiff ℝ 2 f) (e : Shape n) : ContDiff ℝ 1 (dir e f) :=
  (h.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

theorem kin_cont {f : Shape n → V} (h : ContDiff ℝ 2 f) : Continuous (kin f) :=
  (continuous_finset_sum _ fun j _ => dir_cont (dir_smooth h (axis j)) (axis j)).neg

theorem kin_bounded {f : Shape n → V} (c : HasCompactSupport f) : HasCompactSupport (kin f) := by
  refine c.mono' fun x hx => ?_
  by_contra m
  refine hx ?_
  have z : ∀ j, dir (axis j) (dir (axis j) f) x = 0 := fun j => by
    have s1 : tsupport (dir (axis j) f) ⊆ tsupport f := closure_minimal (fun y hy => by
      by_contra n
      have : fderiv ℝ f y = 0 := image_eq_zero_of_notMem_tsupport fun k => n (tsupport_fderiv_subset ℝ k)
      exact hy (by simp [dir, this])) (isClosed_tsupport f)
    have : fderiv ℝ (dir (axis j) f) x = 0 := image_eq_zero_of_notMem_tsupport fun k => m (s1 (tsupport_fderiv_subset ℝ k))
    simp [dir] at this ⊢
    rw [this]; rfl
  simp [kin, z]

theorem kin_with {f g : Shape n → V} (hf : ContDiff ℝ 2 f) (cf : HasCompactSupport f) (hg : ContDiff ℝ 2 g) (cg : HasCompactSupport g) :
    inner ℂ (pack f) (pack (kin g)) = ∑ j, inner ℂ (pack (dir (axis j) f)) (pack (dir (axis j) g)) := by
  have e : pack (kin g) = -∑ j, pack (dir (axis j) (dir (axis j) g)) := by
    ext x
    have s : ∀ t : Finset (Fin n), (∑ j ∈ t, pack (dir (axis j) (dir (axis j) g))) x = ∑ j ∈ t, pack (dir (axis j) (dir (axis j) g)) x := fun t => by
      classical
      induction t using Finset.induction_on with
      | empty => simp
      | insert a t h ih => rw [Finset.sum_insert h, Finset.sum_insert h, add_at, ih]
    rw [neg_at, s, pack_at (kin_cont hg) (kin_bounded cg), kin]
    congr 1
    exact Finset.sum_congr rfl fun j _ => (pack_at (dir_cont (dir_smooth hg _) _) (dir_bounded (dir_bounded cg _) _) x).symm
  rw [e, inner_neg_right, inner_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [parts (hf.of_le (by norm_num)) cf (dir_smooth hg _) (dir_bounded cg _), neg_neg]

/-- **The kinetic energy is symmetric and not negative.** -/
theorem kin_sym {f g : Shape n → V} (hf : ContDiff ℝ 2 f) (cf : HasCompactSupport f) (hg : ContDiff ℝ 2 g) (cg : HasCompactSupport g) :
    inner ℂ (pack f) (pack (kin g)) = inner ℂ (pack (kin f)) (pack g) := by
  rw [kin_with hf cf hg cg, ← inner_conj_symm (pack (kin f)), kin_with hg cg hf cf, map_sum]
  exact Finset.sum_congr rfl fun j _ => (inner_conj_symm _ _).symm

theorem kin_pos {f : Shape n → V} (hf : ContDiff ℝ 2 f) (cf : HasCompactSupport f) : 0 ≤ (inner ℂ (pack f) (pack (kin f))).re := by
  rw [kin_with hf cf hf cf, Complex.re_sum]
  exact Finset.sum_nonneg fun j _ => inner_self_nonneg (𝕜 := ℂ)

#print axioms flows
#print axioms moves
#print axioms parts
#print axioms kin_sym
#print axioms kin_pos
end Paths
