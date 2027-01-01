import Even
import Mathlib.Data.Fintype.Card
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Basic

/- The other kind of spacetime to which a theorem of `Layers` applies: places that do not influence each other. The clock at every place goes on by itself. Then every function without jumps that gives a time to each place is a moment. This is how it is for the time that dust gives, and for a finite number of separate clocks. -/
namespace Independent
open Set Filter Topology Layers

/-- An event: a time and a place. -/
def Spot (X : Type*) := ℝ × X

variable {X : Type*} [MetricSpace X]

instance : TopologicalSpace (Spot X) := inferInstanceAs (TopologicalSpace (ℝ × X))
instance : T2Space (Spot X) := inferInstanceAs (T2Space (ℝ × X))
instance : FirstCountableTopology (Spot X) := inferInstanceAs (FirstCountableTopology (ℝ × X))

/-- An event influences what happens later at the same place, and nothing else. -/
instance : PartialOrder (Spot X) where
  le p q := p.2 = q.2 ∧ p.1 ≤ q.1
  le_refl p := ⟨rfl, le_rfl⟩
  le_trans p q r h k := ⟨h.1.trans k.1, h.2.trans k.2⟩
  le_antisymm p q h k := Prod.ext (le_antisymm h.2 k.2) h.1

omit [MetricSpace X] in
theorem le_iff {p q : Spot X} : p ≤ q ↔ p.2 = q.2 ∧ p.1 ≤ q.1 := Iff.rfl

omit [MetricSpace X] in
theorem lt_iff {p q : Spot X} : p < q ↔ p.2 = q.2 ∧ p.1 < q.1 :=
  ⟨fun h => ⟨h.le.1, lt_of_le_of_ne h.le.2 fun e => h.ne (Prod.ext e h.le.1)⟩, fun h => lt_of_le_of_ne ⟨h.1, h.2.le⟩ fun e => h.2.ne (congrArg Prod.fst e)⟩

/-- The events up to a moment. -/
def upto (T : C(X, ℝ)) : Set (Spot X) := {e | e.1 ≤ T e.2}

theorem inside {T : C(X, ℝ)} {e : Spot X} : e ∈ interior (upto T) ↔ e.1 < T e.2 := by
  constructor
  · intro h
    have c : Tendsto (fun s : ℝ => ((s, e.2) : Spot X)) (𝓝 e.1) (𝓝 e) := (Continuous.prodMk_left e.2).tendsto e.1
    obtain ⟨s, h₁, h₂⟩ := ((frequently_gt_nhds e.1).and_eventually (c.eventually (mem_interior_iff_mem_nhds.mp h))).exists
    exact lt_of_lt_of_le h₁ h₂
  · exact fun h => interior_maximal (t := {x : Spot X | x.1 < T x.2}) (fun x hx => le_of_lt (show x.1 < T x.2 from hx)) (isOpen_lt continuous_fst (T.continuous.comp continuous_snd)) h

theorem nowhere (T U : C(X, ℝ)) : upto T ⊆ upto U ↔ ∀ x, T x ≤ U x :=
  ⟨fun k x => k (show ((T x, x) : Spot X) ∈ upto T from le_refl (T x)), fun k e (he : e.1 ≤ T e.2) => he.trans (k e.2)⟩

/-- From two sequences of numbers that go to zero one can pick infinitely many, such that of any two the later one is much smaller. -/
theorem pick {a b δ ε : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) (hb : Tendsto b atTop (𝓝 0)) (hδ : ∀ n, 0 < δ n) (hε : ∀ n, 0 < ε n) :
    ∃ n m : ℕ → ℕ, StrictMono n ∧ StrictMono m ∧ (∀ k, b (m k) ≤ δ (n k)) ∧ ∀ k l, k < l → a (n l) ≤ δ (n k) ∧ a (n l) ≤ ε (m k) ∧ b (m l) ≤ δ (n k) ∧ b (m l) ≤ ε (m k) := by
  have ea : ∀ e : ℝ, 0 < e → ∀ᶠ i in atTop, a i ≤ e := fun e he => (ha.eventually (gt_mem_nhds he)).mono fun _ h => le_of_lt h
  have eb : ∀ e : ℝ, 0 < e → ∀ᶠ i in atTop, b i ≤ e := fun e he => (hb.eventually (gt_mem_nhds he)).mono fun _ h => le_of_lt h
  obtain ⟨f, f₁, f₂⟩ := exists_seq_of_forall_finset_exists (α := ℕ × ℕ) (fun x => b x.2 ≤ δ x.1)
    (fun x y => (x.1 < y.1 ∧ x.2 < y.2) ∧ a y.1 ≤ δ x.1 ∧ a y.1 ≤ ε x.2 ∧ b y.2 ≤ δ x.1 ∧ b y.2 ≤ ε x.2) fun s _ => by
      have A : ∀ᶠ i in atTop, ∀ x ∈ s, x.1 < i ∧ a i ≤ δ x.1 ∧ a i ≤ ε x.2 := (eventually_all_finset s).mpr fun x _ => (eventually_gt_atTop x.1).and ((ea _ (hδ _)).and (ea _ (hε _)))
      have B : ∀ᶠ i in atTop, ∀ x ∈ s, x.2 < i ∧ b i ≤ δ x.1 ∧ b i ≤ ε x.2 := (eventually_all_finset s).mpr fun x _ => (eventually_gt_atTop x.2).and ((eb _ (hδ _)).and (eb _ (hε _)))
      obtain ⟨i, hi⟩ := A.exists
      obtain ⟨j, hj, hj'⟩ := (B.and (eb _ (hδ i))).exists
      exact ⟨(i, j), hj', fun x hx => ⟨⟨(hi x hx).1, (hj x hx).1⟩, (hi x hx).2.1, (hi x hx).2.2, (hj x hx).2.1, (hj x hx).2.2⟩⟩
  exact ⟨fun k => (f k).1, fun k => (f k).2, fun k l h => (f₂ k l h).1.1, fun k l h => (f₂ k l h).1.2, f₁, fun k l h => (f₂ k l h).2⟩

/-- Half of a distance, or one if it is zero. -/
noncomputable def half (a : ℝ) : ℝ := if a = 0 then 1 else a / 2

theorem half_pos' {a : ℝ} (ha : 0 ≤ a) : 0 < half a := by
  unfold half
  split_ifs with h
  · exact one_pos
  · exact half_pos (lt_of_le_of_ne ha (Ne.symm h))

theorem far {a b d : ℝ} (h : b ≤ half a) (h₁ : a - b ≤ d) (h₂ : b - a ≤ d) : a ≤ 3 * d ∧ b ≤ 3 * d := by
  unfold half at h
  split_ifs at h with z
  · rw [z] at h₂ h₁ ⊢; constructor <;> linarith
  · constructor <;> linarith

/-- A hill of the height `h` at the place `w`, which ends at a third of the distance `a`. -/
noncomputable def hill (w : X) (a h : ℝ) (z : X) : ℝ := (if a = 0 then 0 else h) * max 0 (1 - dist z w * (3 / a))

theorem hill_cont (w : X) (a h : ℝ) : Continuous (hill w a h) := by unfold hill; fun_prop

theorem hill_top (w : X) (a h : ℝ) : hill w a h w = if a = 0 then 0 else h := by
  unfold hill
  rw [dist_self, zero_mul, sub_zero, max_eq_right zero_le_one, mul_one]

theorem hill_out {w z : X} {a h : ℝ} (ha : 0 ≤ a) (l : a ≤ 3 * dist z w) : hill w a h z = 0 := by
  unfold hill
  split_ifs with e
  · rw [zero_mul]
  · have : 0 < a := lt_of_le_of_ne ha (Ne.symm e)
    rw [max_eq_left, mul_zero]
    rw [mul_div_assoc', sub_nonpos, le_div_iff₀ this]
    linarith

theorem hill_low {w z : X} {a h B : ℝ} (ha : 0 ≤ a) (h0 : 0 ≤ h) (hB : h ≤ B) : ‖hill w a h z‖ ≤ B := by
  have n : 0 ≤ dist z w * (3 / a) := by positivity
  have m : max 0 (1 - dist z w * (3 / a)) ≤ 1 := max_le zero_le_one (by linarith)
  have m0 : 0 ≤ max 0 (1 - dist z w * (3 / a)) := le_max_left _ _
  unfold hill
  split_ifs
  · rw [zero_mul, norm_zero]; linarith
  · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h0 m0)]
    nlinarith

/-- A moment can turn after infinitely many events of one kind and before infinitely many of the other kind. -/
theorem turns {s r : ℕ → Spot X} {p : Spot X} (hs : Tendsto s atTop (𝓝 p)) (hr : Tendsto r atTop (𝓝 p)) (h₁ : ∀ n, ¬p ≤ s n) (h₂ : ∀ n, ¬r n ≤ p) : ∃ T : C(X, ℝ), (∃ᶠ n in atTop, s n ∈ interior (upto T)) ∧ ∃ᶠ n in atTop, r n ∉ upto T := by
  have key : ∀ q : ℕ → Spot X, Tendsto q atTop (𝓝 p) → ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, |(q (φ k)).1 - p.1| ≤ (1 / 2 : ℝ) ^ k := fun q hq => by
    have t : Tendsto (fun n => |(q n).1 - p.1|) atTop (𝓝 0) := by
      have := ((continuous_fst.tendsto (p : ℝ × X)).comp hq).sub_const p.1
      have := this.abs
      rwa [sub_self, abs_zero] at this
    exact extraction_forall_of_eventually fun k => (t.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < (1 / 2) ^ k))).mono fun _ h => le_of_lt h
  obtain ⟨φ, mφ, hφ⟩ := key s hs
  obtain ⟨ψ, mψ, hψ⟩ := key r hr
  have dz : ∀ q : ℕ → Spot X, Tendsto q atTop (𝓝 p) → Tendsto (fun n => dist (q n).2 p.2) atTop (𝓝 0) := fun q hq => tendsto_iff_dist_tendsto_zero.mp ((continuous_snd.tendsto (p : ℝ × X)).comp hq)
  let a : ℕ → ℝ := fun k => dist (s (φ k)).2 p.2
  let b : ℕ → ℝ := fun k => dist (r (ψ k)).2 p.2
  have a0 : ∀ n, 0 ≤ a n := fun n => dist_nonneg
  have b0 : ∀ n, 0 ≤ b n := fun n => dist_nonneg
  obtain ⟨n, m, mn, mm, near, late⟩ := pick (a := a) (b := b) (dz _ (hs.comp mφ.tendsto_atTop)) (dz _ (hr.comp mψ.tendsto_atTop)) (fun k => half_pos' (a0 k)) fun k => half_pos' (b0 k)
  have tri : ∀ x y : X, dist x p.2 - dist y p.2 ≤ dist x y ∧ dist y p.2 - dist x p.2 ≤ dist x y := fun x y => abs_sub_le_iff.mp (abs_dist_sub_le x y p.2)
  -- The hills do not overlap.
  have ss : ∀ k l, k ≠ l → a (n l) ≤ 3 * dist (s (φ (n k))).2 (s (φ (n l))).2 := fun k l ne => by
    rcases lt_or_gt_of_ne ne with h | h
    · exact (far (late k l h).1 (tri _ _).1 (tri _ _).2).2
    · rw [dist_comm]; exact (far (late l k h).1 (tri _ _).1 (tri _ _).2).1
  have rr : ∀ k l, k ≠ l → b (m l) ≤ 3 * dist (r (ψ (m k))).2 (r (ψ (m l))).2 := fun k l ne => by
    rcases lt_or_gt_of_ne ne with h | h
    · exact (far (late k l h).2.2.2 (tri _ _).1 (tri _ _).2).2
    · rw [dist_comm]; exact (far (late l k h).2.2.2 (tri _ _).1 (tri _ _).2).1
  have sr : ∀ k l, a (n k) ≤ 3 * dist (s (φ (n k))).2 (r (ψ (m l))).2 ∧ b (m l) ≤ 3 * dist (s (φ (n k))).2 (r (ψ (m l))).2 := fun k l => by
    rcases le_or_gt k l with h | h
    · refine far ?_ (tri _ _).1 (tri _ _).2
      rcases h.eq_or_lt with rfl | h
      · exact near k
      · exact (late k l h).2.2.1
    · rw [dist_comm]
      exact (far (late l k h).2.1 (tri _ _).1 (tri _ _).2).symm
  let H : ℕ → ℝ := fun k => |(s (φ (n k))).1 - p.1| + (1 / 2) ^ k
  let G : ℕ → ℝ := fun k => |(r (ψ (m k))).1 - p.1| + (1 / 2) ^ k
  let F : ℕ → X → ℝ := fun k => hill (s (φ (n k))).2 (a (n k)) (H k)
  let D : ℕ → X → ℝ := fun k => hill (r (ψ (m k))).2 (b (m k)) (G k)
  have pw : ∀ {j k : ℕ}, k ≤ j → (1 / 2 : ℝ) ^ j ≤ (1 / 2) ^ k := fun h => pow_le_pow_of_le_one (by norm_num) (by norm_num) h
  have HB : ∀ k, H k ≤ (1 / 2) ^ k + (1 / 2) ^ k := fun k => add_le_add_right ((hφ (n k)).trans (pw (mn.id_le k))) _
  have GB : ∀ k, G k ≤ (1 / 2) ^ k + (1 / 2) ^ k := fun k => add_le_add_right ((hψ (m k)).trans (pw (mm.id_le k))) _
  have H0 : ∀ k, 0 < H k := fun k => add_pos_of_nonneg_of_pos (abs_nonneg _) (by positivity)
  have G0 : ∀ k, 0 < G k := fun k => add_pos_of_nonneg_of_pos (abs_nonneg _) (by positivity)
  have su : Summable fun k : ℕ => (1 / 2 : ℝ) ^ k + (1 / 2) ^ k := summable_geometric_two.add summable_geometric_two
  have cF : Continuous fun z => ∑' k, F k z := continuous_tsum (fun k => hill_cont _ _ _) su fun k z => hill_low (a0 _) (H0 k).le (HB k)
  have cD : Continuous fun z => ∑' k, D k z := continuous_tsum (fun k => hill_cont _ _ _) su fun k z => hill_low (b0 _) (G0 k).le (GB k)
  let T : C(X, ℝ) := ⟨fun z => p.1 + ∑' k, F k z - ∑' k, D k z, (continuous_const.add cF).sub cD⟩
  have Ts : ∀ k, T (s (φ (n k))).2 = p.1 + if a (n k) = 0 then 0 else H k := fun k => by
    show p.1 + ∑' j, F j (s (φ (n k))).2 - ∑' j, D j (s (φ (n k))).2 = _
    rw [tsum_eq_single k fun j ne => hill_out (a0 _) (ss k j ne.symm), hill_top, show (fun j => D j (s (φ (n k))).2) = fun _ => 0 from funext fun j => hill_out (b0 _) (sr k j).2, tsum_zero, sub_zero]
  have Tr : ∀ k, T (r (ψ (m k))).2 = p.1 - if b (m k) = 0 then 0 else G k := fun k => by
    show p.1 + ∑' j, F j (r (ψ (m k))).2 - ∑' j, D j (r (ψ (m k))).2 = _
    rw [tsum_eq_single k fun j ne => hill_out (b0 _) (rr k j ne.symm), hill_top, show (fun j => F j (r (ψ (m k))).2) = fun _ => 0 from funext fun j => hill_out (a0 _) (by rw [dist_comm]; exact (sr j k).1), tsum_zero, add_zero]
  refine ⟨T, frequently_atTop.mpr fun N => ⟨φ (n N), (mφ.comp mn).id_le N, inside.mpr ?_⟩, frequently_atTop.mpr fun N => ⟨ψ (m N), (mψ.comp mm).id_le N, fun k => ?_⟩⟩
  · rw [Ts]
    split_ifs with e
    · have := h₁ (φ (n N))
      rw [le_iff] at this
      push_neg at this
      rw [add_zero]
      exact this (dist_eq_zero.mp e).symm
    · have : (s (φ (n N))).1 - p.1 ≤ |(s (φ (n N))).1 - p.1| := le_abs_self _
      have h2 : (0 : ℝ) < (1 / 2) ^ N := by positivity
      show _ < p.1 + (|(s (φ (n N))).1 - p.1| + (1 / 2) ^ N)
      linarith
  · have k : (r (ψ (m N))).1 ≤ T (r (ψ (m N))).2 := k
    rw [Tr] at k
    split_ifs at k with e
    · rw [sub_zero] at k
      exact h₂ (ψ (m N)) ⟨dist_eq_zero.mp e, k⟩
    · have : -((r (ψ (m N))).1 - p.1) ≤ |(r (ψ (m N))).1 - p.1| := neg_le_abs _
      have h2 : (0 : ℝ) < (1 / 2) ^ N := by positivity
      have k : (r (ψ (m N))).1 ≤ p.1 - (|(r (ψ (m N))).1 - p.1| + (1 / 2) ^ N) := k
      linarith

/-- **Separate places have all that the theorem needs**, if the space of the places is closed. A finite number of places is such a space. -/
theorem moments [CompactSpace X] : Moments (upto (X := X)) where
  closed := fun T => isClosed_le continuous_fst (T.continuous.comp continuous_snd)
  strict := fun T p q hp l => inside.mpr (by
    have hp : p.1 ≤ T p.2 := hp
    obtain ⟨e, l⟩ := lt_iff.mp l
    rw [e]; exact l.trans_le hp)
  join := fun p T U hT hU => ⟨⟨fun z => max (T z) (U z), by fun_prop⟩, fun k => (le_max_iff.mp (show p.1 ≤ max (T p.2) (U p.2) from k)).elim hT hU, fun e (h : e.1 ≤ T e.2) => h.trans (le_max_left _ _), fun e (h : e.1 ≤ U e.2) => h.trans (le_max_right _ _)⟩
  meet := fun p T U hT hU => ⟨⟨fun z => min (T z) (U z), by fun_prop⟩, inside.mpr (lt_min (inside.mp hT) (inside.mp hU)), fun e (h : e.1 ≤ min _ _) => h.trans (min_le_left _ _), fun e (h : e.1 ≤ min _ _) => h.trans (min_le_right _ _)⟩
  compact := fun T U => by
    obtain ⟨A, hA⟩ := (isCompact_range T.continuous).bddBelow
    obtain ⟨B, hB⟩ := (isCompact_range U.continuous).bddAbove
    refine (isCompact_Icc.prod isCompact_univ : IsCompact (Icc A B ×ˢ univ : Set (ℝ × X))).closure_of_subset ?_
    rintro e ⟨h₁, h₂⟩
    have h₁ : e.1 ≤ U e.2 := h₁
    have h₂ : T e.2 < e.1 := not_le.mp h₂
    exact ⟨⟨(hA ⟨e.2, rfl⟩).trans h₂.le, h₁.trans (hB ⟨e.2, rfl⟩)⟩, mem_univ _⟩
  part := fun p q h => by
    rcases eq_or_ne q.2 p.2 with e | ne
    · have l : p.1 < q.1 := by
        by_contra no
        exact h ⟨e, not_lt.mp no⟩
      clear h
      refine ⟨ContinuousMap.const X ((p.1 + q.1) / 2), inside.mpr ?_, fun k => ?_⟩
      · show p.1 < (p.1 + q.1) / 2; linarith
      · have k : q.1 ≤ (p.1 + q.1) / 2 := k
        linarith
    · clear h
      have d : 0 < dist p.2 q.2 := dist_pos.mpr ne.symm
      refine ⟨⟨fun z => q.1 - 1 + (p.1 - q.1 + 2) / dist p.2 q.2 * dist z q.2, by fun_prop⟩, inside.mpr ?_, fun k => ?_⟩
      · show p.1 < q.1 - 1 + (p.1 - q.1 + 2) / dist p.2 q.2 * dist p.2 q.2
        rw [div_mul_cancel₀ _ d.ne']; linarith
      · have k : q.1 ≤ q.1 - 1 + (p.1 - q.1 + 2) / dist p.2 q.2 * dist q.2 q.2 := k
        rw [dist_self, mul_zero, add_zero] at k; linarith
  later := fun p => mem_closure_of_frequently_of_tendsto (f := fun s : ℝ => ((s, p.2) : Spot X)) (b := 𝓝 p.1) ((frequently_gt_nhds p.1).mono fun _ hs => lt_iff.mpr ⟨rfl, hs⟩) ((Continuous.prodMk_left p.2).tendsto p.1)
  sooner := fun p => mem_closure_of_frequently_of_tendsto (f := fun s : ℝ => ((s, p.2) : Spot X)) (b := 𝓝 p.1) ((frequently_lt_nhds p.1).mono fun _ hs => lt_iff.mpr ⟨rfl, hs⟩) ((Continuous.prodMk_left p.2).tendsto p.1)

/-- A moment of separate places can turn as sharply as one likes. -/
theorem sharp [CompactSpace X] : Sharp (upto (X := X)) where
  bounded := fun T U => by
    obtain ⟨A, hA⟩ := (isCompact_range T.continuous).bddBelow
    obtain ⟨B, hB⟩ := (isCompact_range U.continuous).bddAbove
    refine IsCompact.of_isClosed_subset (s := (Icc A B ×ˢ univ : Set (ℝ × X))) (isCompact_Icc.prod isCompact_univ) ((isClosed_le continuous_fst (U.continuous.comp continuous_snd)).sdiff isOpen_interior) ?_
    rintro e ⟨h₁, h₂⟩
    have h₁ : e.1 ≤ U e.2 := h₁
    rw [inside, not_lt] at h₂
    exact ⟨⟨(hA ⟨e.2, rfl⟩).trans h₂, h₁.trans (hB ⟨e.2, rfl⟩)⟩, mem_univ _⟩
  turn := fun s r p hs hr h₁ h₂ => turns hs hr h₁ h₂
  dense := fun p q l => by
    obtain ⟨e, l⟩ := lt_iff.mp l
    exact ⟨((p.1 + q.1) / 2, p.2), lt_iff.mpr ⟨rfl, by show p.1 < (p.1 + q.1) / 2; linarith⟩, lt_iff.mpr ⟨e, by show (p.1 + q.1) / 2 < q.1; linarith⟩⟩

/-- If two events can influence a third one, then one of the two can influence the other one. This is so for separate places, and for no universe with light and more than one place. -/
def Rows (M : Type*) [PartialOrder M] : Prop := ∀ p q r : M, p ≤ r → q ≤ r → p ≤ q ∨ q ≤ p

omit [MetricSpace X] in
theorem rows : Rows (Spot X) := fun p q _ h k => (le_total p.1 q.1).elim (fun l => Or.inl ⟨h.1.trans k.1.symm, l⟩) fun l => Or.inr ⟨k.1.trans h.1.symm, l⟩

#print axioms pick
#print axioms turns
#print axioms moments
#print axioms sharp
#print axioms rows
end Independent
