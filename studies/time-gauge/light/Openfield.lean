import Openpaths
import Lightclock
import Cutlight

/- **Infinitely many waves of light act on matter with their true strength.** There are at most countably many waves. Each wave `k` gives or takes single quanta, and the matter is changed by the bounded quantity `A k`. The strength is the root of the number of quanta, so it has no bound. The squares of the `‖A k‖` have a finite sum. Then the sum over all waves converges for every state and every pattern of quanta (`out_adds`). The energy between matter and light is of the kind of `Openlaw.Steps`: it changes the number of all quanta by at most one, and on states with at most `L` quanta it has the bound `2 √(∑ ‖A k‖ ^ 2) √(L + 1)` (`steps`). -/
namespace Openfield
open scoped InnerProductSpace Topology
open ContinuousLinearMap MeasureTheory Filter Anyrest Openlaw Openpaths Stored Waveclocks Truecounts Atomlight
open OneTime (turn turn_norm turn_add)

section sums

/-- The inequality of Cauchy and Schwarz for infinite sums of vectors. -/
theorem schwarz {I V : Type*} [NormedAddCommGroup V] [CompleteSpace V] {a b : I → ℝ} {v : I → V} (ha : Summable fun i => a i ^ 2) (hb : Summable fun i => b i ^ 2) (a0 : ∀ i, 0 ≤ a i) (b0 : ∀ i, 0 ≤ b i) (hv : ∀ i, ‖v i‖ ≤ a i * b i) :
    Summable v ∧ ‖∑' i, v i‖ ^ 2 ≤ (∑' i, a i ^ 2) * ∑' i, b i ^ 2 := by
  have s : Summable v := Summable.of_norm_bounded (Lightclock.products ha hb a0 b0) hv
  refine ⟨s, le_of_tendsto ((s.hasSum.norm).pow 2) (Eventually.of_forall fun t => ?_)⟩
  have k := (norm_sum_le t v).trans (Finset.sum_le_sum fun i _ => hv i)
  refine (pow_le_pow_left₀ (norm_nonneg _) k 2).trans ((Finset.sum_mul_sq_le_sq_mul_sq t a b).trans ?_)
  exact mul_le_mul (ha.sum_le_tsum t fun i _ => sq_nonneg _) (hb.sum_le_tsum t fun i _ => sq_nonneg _) (Finset.sum_nonneg fun i _ => sq_nonneg _) (tsum_nonneg fun i => sq_nonneg _)

end sums

section pack
variable {κ : Type*} [Countable κ] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

omit [InnerProductSpace ℂ W] in
theorem pack_mem {φ : (κ →₀ ℕ) → W} (h : Summable fun n => ‖φ n‖ ^ 2) : MemLp φ 2 (Measure.count : Measure (κ →₀ ℕ)) :=
  (memLp_two_iff_integrable_sq_norm StronglyMeasurable.of_discrete.aestronglyMeasurable).mpr (integrable_count_iff.mpr h.norm)

/-- A state of the field and the matter from one state of the matter for each pattern. -/
noncomputable def pack (φ : (κ →₀ ℕ) → W) (h : Summable fun n => ‖φ n‖ ^ 2) : Field κ W := (pack_mem h).toLp φ

omit [InnerProductSpace ℂ W] in
theorem pack_at {φ : (κ →₀ ℕ) → W} (h : Summable fun n => ‖φ n‖ ^ 2) (n : κ →₀ ℕ) : pack φ h n = φ n := at_ (pack_mem h) n

theorem size_all (v : Field κ W) : Summable fun n => ‖v n‖ ^ 2 := (Cutlight.size_sum v).summable

end pack

section field
variable {κ : Type*}

/-- The number of all quanta in a pattern. Only finitely many waves have quanta in it. -/
def total (n : κ →₀ ℕ) : ℕ := n.sum fun _ m => m

theorem total_more (n : κ →₀ ℕ) (k : κ) : total (n + Finsupp.single k 1) = total n + 1 := by
  classical
  rw [total, Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl, Finsupp.sum_single_index rfl]
  rfl

theorem le_total (n : κ →₀ ℕ) (k : κ) : n k ≤ total n := by
  by_cases h : k ∈ n.support
  · exact Finset.single_le_sum (f := fun k => n k) (fun _ _ => Nat.zero_le _) h
  · rw [Finsupp.notMem_support_iff.mp h]; exact Nat.zero_le _

theorem total_sum (n : κ →₀ ℕ) : HasSum (fun k => (n k : ℝ)) (total n) := by
  have : (total n : ℝ) = ∑ k ∈ n.support, (n k : ℝ) := by rw [total, Finsupp.sum, Nat.cast_sum]
  rw [this]
  exact hasSum_sum_of_ne_finset_zero fun k hk => by rw [Finsupp.notMem_support_iff.mp hk, Nat.cast_zero]

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

/-- One quantum of any wave is taken out, and the matter is changed by the adjoint of `A k`. The root is that of true light. -/
noncomputable def out (A : κ → W →L[ℂ] W) (φ : (κ →₀ ℕ) → W) (n : κ →₀ ℕ) : W := ∑' k, (√(n k + 1 : ℕ) : ℂ) • adjoint (A k) (φ (n + Finsupp.single k 1))

/-- One quantum is put into any wave, and the matter is changed by `A k`. Only the waves that have quanta in the pattern `n` give something. -/
noncomputable def into (A : κ → W →L[ℂ] W) (φ : (κ →₀ ℕ) → W) (n : κ →₀ ℕ) : W := ∑' k, (√(n k) : ℂ) • A k (φ (n - Finsupp.single k 1))

/-- **The energy between the matter and all waves.** Each wave gives or takes single quanta with the true strength, the root of the number of quanta. The sum is over all waves. -/
noncomputable def acts (A : κ → W →L[ℂ] W) (φ : (κ →₀ ℕ) → W) (n : κ →₀ ℕ) : W := ∑' k, ((√(n k) : ℂ) • A k (φ (n - Finsupp.single k 1)) + (√(n k + 1 : ℕ) : ℂ) • adjoint (A k) (φ (n + Finsupp.single k 1)))

theorem raise_inj (n : κ →₀ ℕ) : Function.Injective fun k : κ => n + Finsupp.single k 1 := fun _ _ h => Finsupp.single_left_injective one_ne_zero (add_left_cancel h)

theorem out_size (A : κ → W →L[ℂ] W) (φ : (κ →₀ ℕ) → W) (n : κ →₀ ℕ) (k : κ) : ‖(√(n k + 1 : ℕ) : ℂ) • adjoint (A k) (φ (n + Finsupp.single k 1))‖ ≤ ‖A k‖ * (√(n k + 1 : ℕ) * ‖φ (n + Finsupp.single k 1)‖) := by
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), ← LinearIsometryEquiv.norm_map adjoint (A k)]
  have := mul_le_mul_of_nonneg_left ((adjoint (A k)).le_opNorm (φ (n + Finsupp.single k 1))) (Real.sqrt_nonneg (n k + 1 : ℕ))
  linarith

omit [InnerProductSpace ℂ W] [CompleteSpace W] in
theorem near_adds {φ : (κ →₀ ℕ) → W} (hφ : Summable fun n => ‖φ n‖ ^ 2) (n : κ →₀ ℕ) : Summable fun k => (√(n k + 1 : ℕ) * ‖φ (n + Finsupp.single k 1)‖) ^ 2 := by
  refine ((hφ.comp_injective (raise_inj n)).mul_left ((total n : ℝ) + 1)).of_nonneg_of_le (fun k => sq_nonneg _) fun k => ?_
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  exact_mod_cast Nat.succ_le_succ (le_total n k)

variable {A : κ → W →L[ℂ] W}

/-- **The sum over all waves converges**, for every state and every pattern. It is enough that the squares of the strengths have a finite sum. -/
theorem out_adds (hA : Summable fun k => ‖A k‖ ^ 2) {φ : (κ →₀ ℕ) → W} (hφ : Summable fun n => ‖φ n‖ ^ 2) (n : κ →₀ ℕ) : Summable fun k => (√(n k + 1 : ℕ) : ℂ) • adjoint (A k) (φ (n + Finsupp.single k 1)) :=
  (schwarz hA (near_adds hφ n) (fun _ => norm_nonneg _) (fun _ => by positivity) (out_size A φ n)).1

omit [CompleteSpace W] in
theorem into_adds (A : κ → W →L[ℂ] W) (φ : (κ →₀ ℕ) → W) (n : κ →₀ ℕ) : Summable fun k => (√(n k) : ℂ) • A k (φ (n - Finsupp.single k 1)) :=
  summable_of_ne_finset_zero (s := n.support) fun k hk => by rw [Finsupp.notMem_support_iff.mp hk]; simp

theorem acts_parts (hA : Summable fun k => ‖A k‖ ^ 2) {φ : (κ →₀ ℕ) → W} (hφ : Summable fun n => ‖φ n‖ ^ 2) (n : κ →₀ ℕ) : acts A φ n = into A φ n + out A φ n := (into_adds A φ n).tsum_add (out_adds hA hφ n)

variable [Countable κ]

/-- What `L` quanta can give, for all patterns together. -/
theorem out_total (hA : Summable fun k => ‖A k‖ ^ 2) (v : Field κ W) (L : ℕ) :
    Summable (fun n => ‖if total n + 1 ≤ L then out A v n else 0‖ ^ 2) ∧ ∑' n, ‖if total n + 1 ≤ L then out A v n else 0‖ ^ 2 ≤ (∑' k, ‖A k‖ ^ 2) * (L * ‖v‖ ^ 2) := by
  set a := ∑' k, ‖A k‖ ^ 2 with ha
  have a0 : 0 ≤ a := tsum_nonneg fun _ => sq_nonneg _
  set H : (κ →₀ ℕ) × κ → ℝ := fun p => if total p.1 ≤ L then (p.1 p.2 : ℝ) * ‖v p.1‖ ^ 2 else 0 with hH
  have H0 : ∀ p, 0 ≤ H p := fun p => by rw [hH]; dsimp only; split_ifs <;> positivity
  have row : ∀ m, HasSum (fun k => H (m, k)) (if total m ≤ L then (total m : ℝ) * ‖v m‖ ^ 2 else 0) := fun m => by
    by_cases h : total m ≤ L
    · simp only [hH, if_pos h]; exact (total_sum m).mul_right _
    · simp only [hH, if_neg h]; exact hasSum_zero
  have le : ∀ m, (if total m ≤ L then (total m : ℝ) * ‖v m‖ ^ 2 else 0) ≤ L * ‖v m‖ ^ 2 := fun m => by
    split_ifs with h
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (sq_nonneg _)
    · positivity
  have vs := (Cutlight.size_sum v).mul_left (L : ℝ)
  have rs : Summable fun m => if total m ≤ L then (total m : ℝ) * ‖v m‖ ^ 2 else 0 := vs.summable.of_nonneg_of_le (fun m => by split_ifs <;> positivity) le
  have Hs : Summable H := (summable_prod_of_nonneg H0).mpr ⟨fun m => (row m).summable, by simpa only [(row _).tsum_eq] using rs⟩
  have Ht : ∑' p, H p ≤ L * ‖v‖ ^ 2 := by
    rw [Hs.tsum_prod, tsum_congr fun m => (row m).tsum_eq, ← vs.tsum_eq]
    exact rs.tsum_le_tsum le vs.summable
  set σ : (κ →₀ ℕ) × κ → (κ →₀ ℕ) × κ := fun p => (p.1 + Finsupp.single p.2 1, p.2) with hσ
  have inj : Function.Injective σ := fun p q h => by
    have h2 : p.2 = q.2 := (Prod.ext_iff.mp h).2
    have h1 : p.1 + Finsupp.single p.2 1 = q.1 + Finsupp.single q.2 1 := (Prod.ext_iff.mp h).1
    rw [h2] at h1
    exact Prod.ext (add_right_cancel h1) h2
  have Gs : Summable (H ∘ σ) := Hs.comp_injective inj
  have Gt : ∑' p, H (σ p) ≤ L * ‖v‖ ^ 2 := (tsum_comp_le_tsum_of_inj Hs H0 inj).trans Ht
  have Ga := (summable_prod_of_nonneg (f := H ∘ σ) fun p => H0 _).mp Gs
  have each : ∀ n, ‖if total n + 1 ≤ L then out A v n else 0‖ ^ 2 ≤ a * ∑' k, H (σ (n, k)) := fun n => by
    split_ifs with h
    · refine (schwarz hA (near_adds (size_all v) n) (fun _ => norm_nonneg _) (fun _ => by positivity) (out_size A v n)).2.trans (le_of_eq ?_)
      congr 1
      refine tsum_congr fun k => ?_
      simp only [hH, hσ, total_more, if_pos h]
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Finsupp.add_apply, Finsupp.single_eq_same]
    · rw [norm_zero, zero_pow two_ne_zero]
      exact mul_nonneg a0 (tsum_nonneg fun k => H0 _)
  have Gm := Ga.2.mul_left a
  have fs := Gm.of_nonneg_of_le (fun n => sq_nonneg _) each
  refine ⟨fs, (fs.tsum_le_tsum each Gm).trans ?_⟩
  rw [tsum_mul_left]
  refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) Gt) a0
  exact (Gs.tsum_prod).symm

theorem gives_mem (hA : Summable fun k => ‖A k‖ ^ 2) (L : ℕ) (v : Field κ W) : Summable fun n => ‖if total n + 1 ≤ L then out A v n else 0‖ ^ 2 := (out_total hA v L).1

/-- **The waves give a quantum**, if there are at most `L` quanta. This is an operator with a bound. -/
noncomputable def gives (A : κ → W →L[ℂ] W) (hA : Summable fun k => ‖A k‖ ^ 2) (L : ℕ) : Field κ W →L[ℂ] Field κ W :=
  LinearMap.mkContinuous
    { toFun := fun v => pack _ (gives_mem hA L v)
      map_add' := fun v w => same fun n => by
        rw [pack_at, at_add, pack_at, pack_at]
        split_ifs
        · rw [out, out, out, ← (out_adds hA (size_all v) n).tsum_add (out_adds hA (size_all w) n)]
          exact tsum_congr fun k => by rw [at_add, map_add, smul_add]
        · rw [add_zero]
      map_smul' := fun c v => same fun n => by
        rw [pack_at, RingHom.id_apply, at_smul, pack_at]
        split_ifs
        · rw [out, out, ← tsum_const_smul'']
          exact tsum_congr fun k => by rw [at_smul, map_smul, smul_comm]
        · rw [smul_zero] } (√(∑' k, ‖A k‖ ^ 2) * √L) fun v => by
    show ‖pack _ (gives_mem hA L v)‖ ≤ _
    have k := (out_total hA v L).2
    have e := (Cutlight.size_sum (pack _ (gives_mem hA L v))).tsum_eq
    simp only [pack_at] at e
    rw [e] at k
    have a0 : 0 ≤ ∑' k, ‖A k‖ ^ 2 := tsum_nonneg fun _ => sq_nonneg _
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (k.trans (le_of_eq ?_))
    rw [mul_pow, mul_pow, Real.sq_sqrt a0, Real.sq_sqrt (Nat.cast_nonneg _), mul_assoc]

theorem gives_at (hA : Summable fun k => ‖A k‖ ^ 2) (L : ℕ) (v : Field κ W) (n : κ →₀ ℕ) : gives A hA L v n = if total n + 1 ≤ L then out A v n else 0 := pack_at (gives_mem hA L v) n

theorem gives_norm (hA : Summable fun k => ‖A k‖ ^ 2) (L : ℕ) : ‖gives A hA L‖ ≤ √(∑' k, ‖A k‖ ^ 2) * √L := LinearMap.mkContinuous_norm_le _ (by positivity) _

/-- The part of a state with at most `L` quanta. -/
noncomputable def few (L : ℕ) : Field κ W →L[ℂ] Field κ W := weigh (fun n => if total n ≤ L then 1 else 0) fun n => by dsimp only; split_ifs <;> simp

omit [CompleteSpace W] in
theorem few_at (L : ℕ) (v : Field κ W) (n : κ →₀ ℕ) : few L v n = if total n ≤ L then v n else 0 := by
  rw [few, weigh_at]
  split_ifs
  · rw [one_smul]
  · rw [zero_smul]

theorem few_self (L : ℕ) : adjoint (few (κ := κ) (W := W) L) = few L := ContinuousLinearMap.ext fun v => same fun n => ext_inner_left ℂ fun w => by
  classical
  rw [← only_inner, adjoint_inner_right, ← only_inner n w (few L v)]
  have e : few L (only n w) = if total n ≤ L then only n w else 0 := same fun m => by
    rw [few_at]
    split_ifs with h h' h'
    · rfl
    · rw [only_at, at_zero, if_neg fun e : m = n => h' (e ▸ h)]
    · rw [only_at, if_neg fun e : m = n => h (e ▸ h')]
    · rw [at_zero]
  rw [e, only_inner, few_at]
  split_ifs
  · rw [only_inner]
  · rw [inner_zero_left, inner_zero_right]

theorem gives_few (hA : Summable fun k => ‖A k‖ ^ 2) (M L : ℕ) : gives A hA M * few L = gives A hA (min L M) := ContinuousLinearMap.ext fun v => same fun n => by
  rw [ContinuousLinearMap.mul_apply, gives_at, gives_at]
  by_cases h : total n + 1 ≤ L
  · have e : out A (few L v) n = out A v n := tsum_congr fun k => by rw [few_at, total_more, if_pos h]
    rw [e]
    simp only [le_min_iff, h, true_and]
  · have e : out A (few L v) n = 0 := by
      have z : ∀ k, (√(n k + 1 : ℕ) : ℂ) • adjoint (A k) (few L v (n + Finsupp.single k 1)) = 0 := fun k => by rw [few_at, total_more, if_neg h, map_zero, smul_zero]
      rw [out, tsum_congr z, tsum_zero]
    rw [e, ite_self, if_neg fun k => h (le_min_iff.mp k).1]

theorem few_gives (hA : Summable fun k => ‖A k‖ ^ 2) (M L : ℕ) : few L * gives A hA M = gives A hA (min (L + 1) M) := ContinuousLinearMap.ext fun v => same fun n => by
  rw [ContinuousLinearMap.mul_apply, few_at, gives_at, gives_at, ← ite_and]
  simp only [le_min_iff, Nat.succ_le_succ_iff]

theorem takes_few (hA : Summable fun k => ‖A k‖ ^ 2) (M L : ℕ) : adjoint (gives A hA M) * few L = adjoint (gives A hA (min (L + 1) M)) := by
  rw [← few_gives, ← star_eq_adjoint (few L * _), star_mul, star_eq_adjoint, star_eq_adjoint, few_self]

theorem few_takes (hA : Summable fun k => ‖A k‖ ^ 2) (M L : ℕ) : few L * adjoint (gives A hA M) = adjoint (gives A hA (min L M)) := by
  rw [← gives_few, ← star_eq_adjoint (_ * few L), star_mul, star_eq_adjoint, star_eq_adjoint, few_self]

/-- The energy between matter and light, for states with at most `L` quanta. -/
noncomputable def between (A : κ → W →L[ℂ] W) (hA : Summable fun k => ‖A k‖ ^ 2) (L : ℕ) : Field κ W →L[ℂ] Field κ W := gives A hA L + adjoint (gives A hA (L + 1))

omit [CompleteSpace W] in
theorem few_full (v : Field κ W) : Tendsto (fun L => few L v) atTop (𝓝 v) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have lim : Tendsto (fun L : ℕ => ∫ n, ‖(few L v - v) n‖ ^ 2 ∂(Measure.count : Measure (κ →₀ ℕ))) atTop (𝓝 (∫ _, (0 : ℝ) ∂(Measure.count : Measure (κ →₀ ℕ)))) := by
    refine tendsto_integral_of_dominated_convergence (fun n => ‖v n‖ ^ 2) (fun L => StronglyMeasurable.of_discrete.aestronglyMeasurable) (Lp.memLp v).norm.integrable_sq (fun L => Eventually.of_forall fun n => ?_) (Eventually.of_forall fun n => ?_)
    · rw [Real.norm_of_nonneg (sq_nonneg _), at_sub, few_at]
      split_ifs
      · rw [sub_self, norm_zero, zero_pow two_ne_zero]; positivity
      · rw [zero_sub, norm_neg]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (total n)] with L hL
      rw [at_sub, few_at, if_pos hL, sub_self, norm_zero, zero_pow two_ne_zero]
  simp only [← size_at, integral_zero] at lim
  have r := lim.sqrt
  rw [Real.sqrt_zero] at r
  exact r.congr fun L => Real.sqrt_sq (norm_nonneg _)

variable {f : κ → ℝ} {R : ℝ → W ≃ₗᵢ[ℂ] W}

omit [CompleteSpace W] in
/-- The law of the waves and the matter without the energy between them. -/
theorem free_goes (law_ : Goes R) : Goes (law f R) where
  start v := same fun n => by rw [law_at, mul_zero, law_.start]; simp [turn]
  group := Lawstands.field_group law_.group
  cont := Lawstands.field_cont law_.cont

/-- **The energy between matter and all waves changes the number of quanta by at most one, and its strength grows like the root of this number.** -/
theorem steps (law_ : Goes R) (hA : Summable fun k => ‖A k‖ ^ 2) : Steps (law f R) few (between A hA) (2 * √(∑' k, ‖A k‖ ^ 2)) where
  law := free_goes law_
  self := few_self
  nest L M v := same fun n => by rw [few_at, few_at, few_at, ← ite_and]; simp only [le_min_iff]
  short L v := weigh_small v
  full := few_full
  calm L t v := same fun n => by
    rw [few_at, law_at, law_at, few_at]
    split_ifs
    · rfl
    · rw [map_zero, smul_zero]
  less L v := by
    rw [← ContinuousLinearMap.mul_apply, between, add_mul, gives_few, takes_few, between, min_eq_left (Nat.le_succ L), min_eq_left (Nat.le_succ (L + 1))]
  up L v := by
    rw [← ContinuousLinearMap.mul_apply, between, mul_add, few_gives, few_takes, min_self, min_eq_right (by omega)]
  sym L v := by
    rw [← ContinuousLinearMap.mul_apply, between, map_add, adjoint_adjoint, add_mul, gives_few, takes_few, between, min_self, min_eq_left (by omega), add_comm]
  size L := by
    have a := gives_norm hA L
    have b := gives_norm hA (L + 1)
    rw [← LinearIsometryEquiv.norm_map adjoint (gives A hA (L + 1))] at b
    have c : √(∑' k, ‖A k‖ ^ 2) * √L ≤ √(∑' k, ‖A k‖ ^ 2) * √(L + 1) := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_nonneg _)
    push_cast at b
    refine (norm_add_le _ _).trans ?_
    linarith

end field

#print axioms schwarz
#print axioms pack_mem
#print axioms pack_at
#print axioms size_all
#print axioms total_more
#print axioms le_total
#print axioms total_sum
#print axioms raise_inj
#print axioms out_size
#print axioms near_adds
#print axioms out_adds
#print axioms into_adds
#print axioms acts_parts
#print axioms out_total
#print axioms gives_mem
#print axioms gives_at
#print axioms gives_norm
#print axioms few_at
#print axioms few_self
#print axioms gives_few
#print axioms few_gives
#print axioms takes_few
#print axioms few_takes
#print axioms few_full
#print axioms free_goes
#print axioms steps
end Openfield
