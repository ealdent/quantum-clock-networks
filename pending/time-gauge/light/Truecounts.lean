import Counters

/- **Counters with the true strengths.** `Counters.counters` is about counters that take a quantum out with the hand. A real counter uses the lowering operator of the field. It is the hand times the root of the number of quanta. Here the same statement is shown for this operator, divided by `√M`, where `M` is a number of quanta that no used wave exceeds. Every state of a field shows, to such counters, what a classical wave shows that is picked at random. The wave has a random strength in each of its standing waves, the root of a number of quanta, and a random phase. No strength has to be sharp, and no quanta are needed: the root of the number is zero on an empty wave, so the counter does not notice quanta that are put in, except for the change of the strengths. -/
namespace Truecounts
open scoped InnerProductSpace ComplexConjugate
open Overall Histories OneTime Accord Within Unfolds Matched Stored Waveclocks Allwaves Frequent Overtones Travels Anyroom ContinuousLinearMap MeasureTheory
open Counters

section weigh
variable {κ : Type*} [Countable κ] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

omit [Countable κ] [InnerProductSpace ℂ W] in
theorem at_sub (u v : Field κ W) (n : κ →₀ ℕ) : (u - v) n = u n - v n := Measure.ae_count_iff.mp (Lp.coeFn_sub u v) n

omit [Countable κ] [InnerProductSpace ℂ W] in
theorem at_zero (n : κ →₀ ℕ) : (0 : Field κ W) n = 0 := Measure.ae_count_iff.mp (Lp.coeFn_zero W 2 Measure.count) n

omit [Countable κ] [InnerProductSpace ℂ W] in
theorem at_sum {ι : Type*} (s : Finset ι) (F : ι → Field κ W) (n : κ →₀ ℕ) : (∑ i ∈ s, F i) n = ∑ i ∈ s, F i n := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, at_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, at_add, ih]

omit [Countable κ] [InnerProductSpace ℂ W] in
/-- A state that is smaller at every pattern is smaller. -/
theorem norm_le_at {u v : Field κ W} {C : ℝ} (h : ∀ n, ‖u n‖ ≤ C * ‖v n‖) : ‖u‖ ≤ C * ‖v‖ := Lp.norm_le_mul_norm_of_ae_le_mul (Filter.Eventually.of_forall h)

omit [Countable κ] in
theorem size_at (v : Field κ W) : ‖v‖ ^ 2 = ∫ n, ‖v n‖ ^ 2 ∂Measure.count := by rw [← chance_all, chance, Measure.restrict_univ]

omit [InnerProductSpace ℂ W] in
theorem weigh_mem [NormedSpace ℂ W] (g : (κ →₀ ℕ) → ℂ) (hg : ∀ n, ‖g n‖ ≤ 1) (v : Field κ W) : MemLp (fun n => g n • v n) 2 (Measure.count : Measure (κ →₀ ℕ)) :=
  (Lp.memLp v).mono StronglyMeasurable.of_discrete.aestronglyMeasurable (Filter.Eventually.of_forall fun n => by rw [norm_smul]; exact mul_le_of_le_one_left (norm_nonneg _) (hg n))

/-- **A weight for each pattern.** The state at the pattern `n` is multiplied by the number `g n`, which is at most one in size. -/
noncomputable def weigh (g : (κ →₀ ℕ) → ℂ) (hg : ∀ n, ‖g n‖ ≤ 1) : Field κ W →L[ℂ] Field κ W :=
  LinearMap.mkContinuous
    { toFun := fun v => (weigh_mem g hg v).toLp _
      map_add' := fun v v' => same fun n => by rw [at_, at_add, at_add, at_, at_, smul_add]
      map_smul' := fun c v => same fun n => by rw [at_, at_smul, RingHom.id_apply, at_smul, at_, smul_comm] } 1 fun v => by
    rw [one_mul]
    show ‖(weigh_mem g hg v).toLp _‖ ≤ ‖v‖
    rw [Lp.norm_toLp, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top v) (eLpNorm_mono fun n => by rw [norm_smul]; exact mul_le_of_le_one_left (norm_nonneg _) (hg n))

variable {g : (κ →₀ ℕ) → ℂ} {hg : ∀ n, ‖g n‖ ≤ 1}

theorem weigh_at (v : Field κ W) (n : κ →₀ ℕ) : weigh g hg v n = g n • v n := at_ (weigh_mem g hg v) n

theorem weigh_small (v : Field κ W) : ‖weigh g hg v‖ ≤ ‖v‖ := Anyclocks.below (LinearMap.mkContinuous_norm_le _ zero_le_one _) v

end weigh

section root

theorem sqrt_add_le {x y : ℝ} (x0 : 0 ≤ x) (y0 : 0 ≤ y) : √(x + y) ≤ √x + √y := by
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have := mul_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y)
  nlinarith [Real.sq_sqrt x0, Real.sq_sqrt y0]

/-- **The strength of `m` quanta in units of `√M`**, with at most `M` quanta counted. For `m ≤ M` it is `√(m / M)`. -/
noncomputable def root (M m : ℕ) : ℝ := √((min m M : ℕ) / M)

theorem root_nonneg (M m : ℕ) : 0 ≤ root M m := Real.sqrt_nonneg _

theorem root_le_one (M m : ℕ) : root M m ≤ 1 := Real.sqrt_le_one.mpr (div_le_one_of_le₀ (by exact_mod_cast min_le_right m M) (Nat.cast_nonneg M))

theorem root_norm (M m : ℕ) : ‖(root M m : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (root_nonneg _ _)]
  exact root_le_one _ _

/-- `b` more quanta change the strength by at most `√(b / M)`. -/
theorem root_step (M a b : ℕ) : |root M (a + b) - root M a| ≤ √(b / M) := by
  have M0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have lo : root M a ≤ root M (a + b) := Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by exact_mod_cast (min_le_min_right M (Nat.le_add_right a b))) M0)
  have hi : root M (a + b) ≤ root M a + √(b / M) := by
    refine le_trans (Real.sqrt_le_sqrt ?_) (sqrt_add_le (by positivity) (by positivity))
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ M0
    have : min (a + b) M ≤ min a M + b := by omega
    exact_mod_cast this
  rw [abs_le]
  constructor <;> linarith

end root

section strong
variable {κ : Type*} [Countable κ] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

/-- The state at each pattern is multiplied by the strength of the wave `k` there. -/
noncomputable def dim (k : κ) (M : ℕ) : Field κ W →L[ℂ] Field κ W := weigh (fun n => (root M (n k) : ℂ)) fun _ => root_norm _ _

omit [CompleteSpace W] in
theorem dim_at (k : κ) (M : ℕ) (v : Field κ W) (n : κ →₀ ℕ) : dim k M v n = (root M (n k) : ℂ) • v n := weigh_at v n

omit [CompleteSpace W] in
theorem dim_small (k : κ) (M : ℕ) (v : Field κ W) : ‖dim k M v‖ ≤ ‖v‖ := weigh_small v

/-- **The lowering operator of the wave `k`, in units of `√M`.** It takes one quantum out, and it multiplies by the root of the number of quanta that were there, divided by `√M`. Numbers above `M` count as `M`. So it is at most one in size. -/
noncomputable def strong (k : κ) (M : ℕ) : Field κ W →L[ℂ] Field κ W := hand k * dim k M

theorem strong_at (k : κ) (M : ℕ) (v : Field κ W) (n : κ →₀ ℕ) : strong k M v n = (root M (n k + 1) : ℂ) • v (n + Finsupp.single k 1) := by
  rw [strong, ContinuousLinearMap.mul_apply, hand_at, dim_at, Finsupp.add_apply, Finsupp.single_eq_same]

theorem hand_small (k : κ) (v : Field κ W) : ‖hand k v‖ ≤ ‖v‖ := Anyclocks.below (swap_small _ _) v

theorem strong_small (k : κ) (M : ℕ) (v : Field κ W) : ‖strong k M v‖ ≤ ‖v‖ := by
  rw [strong, ContinuousLinearMap.mul_apply]
  exact (hand_small k _).trans (dim_small k M v)

/-- Taking quanta out and multiplying by a strength can be done in either order, up to the change of the strength. -/
theorem take_dim (q : κ →₀ ℕ) (i : κ) (M : ℕ) {L : ℕ} (hq : q i ≤ L) (v : Field κ W) : ‖take q (dim i M v) - dim i M (take q v)‖ ≤ √(L / M) * ‖v‖ := by
  refine (norm_le_at (v := take q v) fun n => ?_).trans (mul_le_mul_of_nonneg_left (take_small q v) (Real.sqrt_nonneg _))
  rw [at_sub, take_at, dim_at, dim_at, take_at, Finsupp.add_apply, ← sub_smul, norm_smul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact (root_step M (n i) (q i)).trans (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by exact_mod_cast hq) (Nat.cast_nonneg M)))

theorem hand_dim (i k : κ) (M : ℕ) (v : Field κ W) : ‖hand i (dim k M v) - dim k M (hand i v)‖ ≤ √(1 / M) * ‖v‖ := by
  classical
  have := take_dim (Finsupp.single i 1) k M (L := 1) (by rw [Finsupp.single_apply]; split_ifs <;> simp) v
  rwa [← hand_take, Nat.cast_one] at this

theorem put_at (p : κ →₀ ℕ) (z : Field κ W) (m : κ →₀ ℕ) : adjoint (take (W := W) p) z (m + p) = z m := raise_at (σ := (· + p)) (hσ := add_left_injective p) z m

theorem put_none (p : κ →₀ ℕ) (z : Field κ W) {n : κ →₀ ℕ} (h : ¬ p ≤ n) : adjoint (take (W := W) p) z n = 0 := raise_none (σ := (· + p)) (hσ := add_left_injective p) z fun x hx => h (by rw [← hx]; exact le_add_self)

/-- Putting quanta in and multiplying by a strength can be done in either order, up to the change of the strength. -/
theorem put_dim (p : κ →₀ ℕ) (k : κ) (M : ℕ) {L : ℕ} (hp : p k ≤ L) (v : Field κ W) : ‖adjoint (take (W := W) p) (dim k M v) - dim k M (adjoint (take (W := W) p) v)‖ ≤ √(L / M) * ‖v‖ := by
  refine (norm_le_at (v := adjoint (take (W := W) p) v) fun n => ?_).trans_eq (by rw [put_norm])
  by_cases h : p ≤ n
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + p := ⟨n - p, (tsub_add_cancel_of_le h).symm⟩
    rw [at_sub, put_at, dim_at, dim_at, put_at, Finsupp.add_apply, ← sub_smul, norm_smul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
    exact (root_step M (m k) (p k)).trans (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by exact_mod_cast hp) (Nat.cast_nonneg M)))
  · simp only [at_sub, dim_at, put_none p _ h, smul_zero, sub_zero, norm_zero, mul_zero, le_refl]

/-- **The strength is zero on an empty wave.** So after the multiplication by the strength of the wave `k`, the hand of this wave loses nothing. -/
theorem dim_whole (k : κ) (M : ℕ) (v : Field κ W) : dim k M v = adjoint (hand (W := W) k) (hand (W := W) k (dim k M v)) := by
  classical
  refine Counters.whole k (same fun n => ?_)
  rw [poor_sub, at_sub, at_zero]
  by_cases h : Finsupp.single k 1 ≤ n
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + Finsupp.single k 1 := ⟨n - Finsupp.single k 1, (tsub_add_cancel_of_le h).symm⟩
    rw [put_at, take_at, sub_self]
  · have z : n k = 0 := by
      by_contra c
      refine h (Finsupp.le_def.mpr fun i => ?_)
      rw [Finsupp.single_apply]
      split_ifs with e
      · subst e
        omega
      · exact Nat.zero_le _
    rw [put_none _ _ h, sub_zero, dim_at, z]
    simp [root]

/-- **The lowering operator does not notice quanta that are put in, except for the change of its strength.** No quanta are needed for this. -/
theorem put_strong (p : κ →₀ ℕ) (k : κ) (M : ℕ) {L : ℕ} (hp : p k ≤ L) (v : Field κ W) : ‖adjoint (take (W := W) p) (strong k M v) - strong k M (adjoint (take (W := W) p) v)‖ ≤ √(L / M) * ‖v‖ := by
  have e : adjoint (take (W := W) p) (strong k M v) - strong k M (adjoint (take (W := W) p) v) = hand (W := W) k (adjoint (take (W := W) p) (dim k M v) - dim k M (adjoint (take (W := W) p) v)) := by
    rw [strong, ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, ← slips p k (dim_whole k M v), map_sub]
  rw [e]
  exact (hand_small k _).trans (put_dim p k M hp v)

end strong

section counters
variable {κ : Type*} [Countable κ] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] {f : κ → ℝ} {E : Type*} [AddCommGroup E] [Module ℂ E]

/-- One operator for each entry of a list, multiplied. -/
noncomputable def run (F : (E →ₗ[ℂ] ℂ) × ℝ → Field κ W →L[ℂ] Field κ W) : List ((E →ₗ[ℂ] ℂ) × ℝ) → (Field κ W →L[ℂ] Field κ W)
  | [] => 1
  | c :: l => F c * run F l

/-- **A counter with the true strength.** At the place `c.1` and at the time `c.2` it takes one quantum out of the field with the lowering operators of the waves in `s`, in units of `√M`. -/
noncomputable def tcount (f : κ → ℝ) (u : κ → E) (s : Finset κ) (M : ℕ) (c : (E →ₗ[ℂ] ℂ) × ℝ) : Field κ W →L[ℂ] Field κ W := ∑ k ∈ s, (c.1 (u k) * turn (-f k * c.2)) • strong k M

/-- What a list of such counts does to a state. The square of the length of what is left is the chance of all these counts together, up to the efficiency of the counters and the unit `M` for each count. -/
noncomputable def tcounts (f : κ → ℝ) (u : κ → E) (s : Finset κ) (M : ℕ) : List ((E →ₗ[ℂ] ℂ) × ℝ) → (Field κ W →L[ℂ] Field κ W) := run (tcount f u s M)

/-- What the counter finds if each wave `k` has the phase `w k`: the strengths stay operators, the hands are replaced by numbers. -/
noncomputable def read (f : κ → ℝ) (u : κ → E) (s : Finset κ) (M : ℕ) (w : κ → ℂ) (c : (E →ₗ[ℂ] ℂ) × ℝ) : Field κ W →L[ℂ] Field κ W := ∑ k ∈ s, (c.1 (u k) * turn (-f k * c.2) * w k) • dim k M

variable {F : (E →ₗ[ℂ] ℂ) × ℝ → Field κ W →L[ℂ] Field κ W} {u : κ → E} {s : Finset κ}

omit [Countable κ] [CompleteSpace W] in
theorem run_small (hF : ∀ c v, ‖F c v‖ ≤ (∑ k ∈ s, ‖c.1 (u k)‖) * ‖v‖) (l : List ((E →ₗ[ℂ] ℂ) × ℝ)) (v : Field κ W) : ‖run F l v‖ ≤ sizes u s l * ‖v‖ := by
  induction l with
  | nil => simp [run, sizes]
  | cons c l ih =>
    rw [run, ContinuousLinearMap.mul_apply, sizes, mul_assoc]
    exact (hF c _).trans (mul_le_mul_of_nonneg_left ih (Finset.sum_nonneg fun _ _ => norm_nonneg _))

omit [Countable κ] [CompleteSpace W] in
/-- If `Z` can be moved through each count up to `r`, it can be moved through the list up to `r` for each count. -/
theorem run_swap (hF : ∀ c v, ‖F c v‖ ≤ (∑ k ∈ s, ‖c.1 (u k)‖) * ‖v‖) {Z : Field κ W →L[ℂ] Field κ W} {r : ℝ} (r0 : 0 ≤ r) (hZ : ∀ c v, ‖Z (F c v) - F c (Z v)‖ ≤ (∑ k ∈ s, ‖c.1 (u k)‖) * (r * ‖v‖)) (l : List ((E →ₗ[ℂ] ℂ) × ℝ)) (v : Field κ W) : ‖Z (run F l v) - run F l (Z v)‖ ≤ l.length * sizes u s l * (r * ‖v‖) := by
  induction l with
  | nil => simp [run]
  | cons c l ih =>
    have C0 : 0 ≤ ∑ k ∈ s, ‖c.1 (u k)‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have e : Z (run F (c :: l) v) - run F (c :: l) (Z v) = (Z (F c (run F l v)) - F c (Z (run F l v))) + F c (Z (run F l v) - run F l (Z v)) := by
      rw [run, ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, map_sub]
      abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have a := (hZ c (run F l v)).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (run_small hF l v) r0) C0)
    have b := (hF c (Z (run F l v) - run F l (Z v))).trans (mul_le_mul_of_nonneg_left ih C0)
    rw [sizes, List.length_cons]
    push_cast
    linarith

theorem tcount_small (u : κ → E) (s : Finset κ) (M : ℕ) (c : (E →ₗ[ℂ] ℂ) × ℝ) (v : Field κ W) : ‖tcount f u s M c v‖ ≤ (∑ k ∈ s, ‖c.1 (u k)‖) * ‖v‖ := by
  rw [tcount, ContinuousLinearMap.sum_apply, Finset.sum_mul]
  refine norm_sum_le_of_le _ fun k _ => ?_
  rw [ContinuousLinearMap.smul_apply, norm_smul, norm_mul, turn_norm, mul_one]
  exact mul_le_mul_of_nonneg_left (strong_small k M v) (norm_nonneg _)

omit [CompleteSpace W] in
theorem read_small (u : κ → E) (s : Finset κ) (M : ℕ) {w : κ → ℂ} (w1 : ∀ k, ‖w k‖ = 1) (c : (E →ₗ[ℂ] ℂ) × ℝ) (v : Field κ W) : ‖read f u s M w c v‖ ≤ (∑ k ∈ s, ‖c.1 (u k)‖) * ‖v‖ := by
  rw [read, ContinuousLinearMap.sum_apply, Finset.sum_mul]
  refine norm_sum_le_of_le _ fun k _ => ?_
  rw [ContinuousLinearMap.smul_apply, norm_smul, norm_mul, norm_mul, turn_norm, w1, mul_one, mul_one]
  exact mul_le_mul_of_nonneg_left (dim_small k M v) (norm_nonneg _)

theorem hand_read (u : κ → E) (s : Finset κ) (M : ℕ) {w : κ → ℂ} (w1 : ∀ k, ‖w k‖ = 1) (i : κ) (c : (E →ₗ[ℂ] ℂ) × ℝ) (v : Field κ W) : ‖hand i (read f u s M w c v) - read f u s M w c (hand i v)‖ ≤ (∑ k ∈ s, ‖c.1 (u k)‖) * (√(1 / M) * ‖v‖) := by
  rw [read, ContinuousLinearMap.sum_apply, ContinuousLinearMap.sum_apply, map_sum, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine norm_sum_le_of_le _ fun k _ => ?_
  rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, map_smul, ← smul_sub, norm_smul, norm_mul, norm_mul, turn_norm, w1, mul_one, mul_one]
  exact mul_le_mul_of_nonneg_left (hand_dim i k M v) (norm_nonneg _)

theorem put_tcount (u : κ → E) (s : Finset κ) (M : ℕ) {p : κ →₀ ℕ} {L : ℕ} (hp : ∀ k, p k ≤ L) (c : (E →ₗ[ℂ] ℂ) × ℝ) (v : Field κ W) : ‖adjoint (take (W := W) p) (tcount f u s M c v) - tcount f u s M c (adjoint (take (W := W) p) v)‖ ≤ (∑ k ∈ s, ‖c.1 (u k)‖) * (√(L / M) * ‖v‖) := by
  rw [tcount, ContinuousLinearMap.sum_apply, ContinuousLinearMap.sum_apply, map_sum, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine norm_sum_le_of_le _ fun k _ => ?_
  rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, map_smul, ← smul_sub, norm_smul, norm_mul, turn_norm, mul_one]
  exact mul_le_mul_of_nonneg_left (put_strong p k M (hp k) v) (norm_nonneg _)

omit [Countable κ] in
theorem all_le (s : Finset κ) (L : ℕ) (k : κ) : all s L k ≤ L := by
  classical
  rw [all, Finsupp.finset_sum_apply]
  simp only [Finsupp.single_apply, Finset.sum_ite_eq']
  split_ifs <;> simp

/-- **Quanta that are put in change the chance of a list of true counts little.** At most `L` quanta are put into each wave of `s`. Each count costs `2 √(L / M)`. No quanta are needed. -/
theorem after_put (u : κ → E) (s : Finset κ) (M : ℕ) {Φ : Field κ W} (one : ‖Φ‖ = 1) {L : ℕ} (l : List ((E →ₗ[ℂ] ℂ) × ℝ)) {p : κ →₀ ℕ} (hp : p ≤ all s L) :
    |‖run (tcount f u s M) l (adjoint (take (W := W) p) Φ)‖ ^ 2 - ‖run (tcount f u s M) l Φ‖ ^ 2| ≤ 2 * l.length * √(L / M) * sizes u s l ^ 2 := by
  have C0 := sizes_nonneg u s l
  have m0 : 0 ≤ √((L : ℝ) / M) := Real.sqrt_nonneg _
  have small := run_small (tcount_small (W := W) (f := f) u s M) l
  have sw := run_swap (tcount_small (W := W) (f := f) u s M) m0 (put_tcount u s M fun k => (Finsupp.le_def.mp hp k).trans (all_le s L k)) l Φ
  generalize run (tcount (W := W) f u s M) l = X at small sw ⊢
  rw [one, mul_one] at sw
  have hA := small (adjoint (take (W := W) p) Φ)
  rw [put_norm, one, mul_one] at hA
  have hB := small Φ
  rw [one, mul_one] at hB
  have hAB : |‖X (adjoint (take (W := W) p) Φ)‖ - ‖X Φ‖| ≤ l.length * sizes u s l * √(L / M) := by
    have := (abs_norm_sub_norm_le (adjoint (take (W := W) p) (X Φ)) (X (adjoint (take (W := W) p) Φ))).trans sw
    rwa [put_norm, abs_sub_comm] at this
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖X (adjoint (take (W := W) p) Φ)‖ + ‖X Φ‖)]
  calc _ ≤ (sizes u s l + sizes u s l) * (l.length * sizes u s l * √(L / M)) := mul_le_mul (add_le_add hA hB) hAB (abs_nonneg _) (by positivity)
    _ = _ := by ring

/-- One count of a state in which the hand of the wave `k` has the value `w k` up to `A + B d k`. -/
theorem tcount_read (u : κ → E) (s : Finset κ) (M : ℕ) {w : κ → ℂ} {v : Field κ W} {d : κ → ℝ} {A B : ℝ} (hv : ∀ k ∈ s, ‖hand k v - w k • v‖ ≤ A + B * d k) (c : (E →ₗ[ℂ] ℂ) × ℝ) : ‖tcount f u s M c v - read f u s M w c v‖ ≤ (∑ k ∈ s, ‖c.1 (u k)‖) * (√(1 / M) * ‖v‖ + A) + B * ∑ k ∈ s, ‖c.1 (u k)‖ * d k := by
  rw [tcount, read, ContinuousLinearMap.sum_apply, ContinuousLinearMap.sum_apply, ← Finset.sum_sub_distrib]
  refine (norm_sum_le_of_le (n := fun k => ‖c.1 (u k)‖ * (√(1 / M) * ‖v‖ + A) + B * (‖c.1 (u k)‖ * d k)) s fun k hk => ?_).trans_eq ?_
  · have e : ((c.1 (u k) * turn (-f k * c.2)) • strong k M) v - ((c.1 (u k) * turn (-f k * c.2) * w k) • dim k M) v = (c.1 (u k) * turn (-f k * c.2)) • ((hand k (dim k M v) - dim k M (hand k v)) + dim k M (hand k v - w k • v)) := by
      rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, strong, ContinuousLinearMap.mul_apply, map_sub, map_smul, sub_add_sub_cancel, smul_sub, smul_smul]
    rw [e, norm_smul, norm_mul, turn_norm, mul_one]
    have := mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add (hand_dim k k M v) ((dim_small k M _).trans (hv k hk)))) (norm_nonneg (c.1 (u k)))
    linarith
  · rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]

/-- What the errors `d k` of the hands add up to over a list of counts. -/
noncomputable def dev (u : κ → E) (s : Finset κ) (d : κ → ℝ) : List ((E →ₗ[ℂ] ℂ) × ℝ) → ℝ
  | [] => 0
  | c :: l => (∑ k ∈ s, ‖c.1 (u k)‖) * dev u s d l + sizes u s l * ∑ k ∈ s, ‖c.1 (u k)‖ * d k

omit [Countable κ] in
theorem dev_nonneg (u : κ → E) (s : Finset κ) {d : κ → ℝ} (d0 : ∀ k, 0 ≤ d k) (l : List ((E →ₗ[ℂ] ℂ) × ℝ)) : 0 ≤ dev u s d l := by
  induction l with
  | nil => exact le_rfl
  | cons c l ih =>
    rw [dev]
    exact add_nonneg (mul_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) ih) (mul_nonneg (sizes_nonneg u s l) (Finset.sum_nonneg fun k _ => mul_nonneg (norm_nonneg _) (d0 k)))

/-- **In a state with nearly sharp hands the true counts find the values of its wave, with the strengths left as they are.** The hand of the wave `k` has the value `w k` up to `d k`. The `i`-th count costs `i / √M` more, because the counts before it have changed the numbers of quanta. -/
theorem tcounts_reads (u : κ → E) (s : Finset κ) (M : ℕ) {w : κ → ℂ} (w1 : ∀ k, ‖w k‖ = 1) {d : κ → ℝ} {ψ : Field κ W} (goes : ∀ k ∈ s, ‖hand k ψ - w k • ψ‖ ≤ d k) (l : List ((E →ₗ[ℂ] ℂ) × ℝ)) : ‖run (tcount f u s M) l ψ - run (read f u s M w) l ψ‖ ≤ sizes u s l * (l.length * (l.length + 1) / 2 * √(1 / M)) * ‖ψ‖ + dev u s d l := by
  induction l with
  | nil => simp [run, dev]
  | cons c l ih =>
    have C0 : 0 ≤ ∑ k ∈ s, ‖c.1 (u k)‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have m0 : 0 ≤ √(1 / (M : ℝ)) := Real.sqrt_nonneg _
    have S0 := sizes_nonneg u s l
    have rs := run_small (F := read (W := W) f u s M w) (read_small u s M w1) l
    have e : run (tcount f u s M) (c :: l) ψ - run (read f u s M w) (c :: l) ψ = tcount f u s M c (run (tcount f u s M) l ψ - run (read f u s M w) l ψ) + (tcount f u s M c (run (read f u s M w) l ψ) - read f u s M w c (run (read f u s M w) l ψ)) := by
      rw [run, run, ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, map_sub]
      abel
    have hv : ∀ k ∈ s, ‖hand k (run (read f u s M w) l ψ) - w k • run (read f u s M w) l ψ‖ ≤ l.length * sizes u s l * (√(1 / M) * ‖ψ‖) + sizes u s l * d k := fun k hk => by
      have e' : hand k (run (read f u s M w) l ψ) - w k • run (read f u s M w) l ψ = (hand k (run (read f u s M w) l ψ) - run (read f u s M w) l (hand k ψ)) + run (read f u s M w) l (hand k ψ - w k • ψ) := by
        rw [map_sub, map_smul]
        abel
      rw [e']
      exact (norm_add_le _ _).trans (add_le_add (run_swap (read_small u s M w1) m0 (hand_read u s M w1 k) l ψ) ((rs _).trans (mul_le_mul_of_nonneg_left (goes k hk) S0)))
    have a := (tcount_small (f := f) u s M c (run (tcount f u s M) l ψ - run (read f u s M w) l ψ)).trans (mul_le_mul_of_nonneg_left ih C0)
    have b := (tcount_read (f := f) u s M hv c).trans (add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_left (rs ψ) m0) _) C0) _)
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [sizes, dev, List.length_cons]
    push_cast
    linarith

omit [Countable κ] in
/-- The errors of the hands in the mean square, for finitely many states together. -/
theorem dev_sq {J : Type*} [Fintype J] (u : κ → E) (s : Finset κ) {d : J → κ → ℝ} (d0 : ∀ j k, 0 ≤ d j k) {y : ℝ} (y0 : 0 ≤ y) (h : ∀ k ∈ s, ∑ j, d j k ^ 2 ≤ y ^ 2) (l : List ((E →ₗ[ℂ] ℂ) × ℝ)) : ∑ j, dev u s (d j) l ^ 2 ≤ (l.length * sizes u s l * y) ^ 2 := by
  induction l with
  | nil => simp [dev]
  | cons c l ih =>
    have C0 : 0 ≤ ∑ k ∈ s, ‖c.1 (u k)‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have S0 := sizes_nonneg u s l
    have m := mink (p := fun j => (∑ k ∈ s, ‖c.1 (u k)‖) * dev u s (d j) l) (q := fun j => sizes u s l * ∑ k ∈ s, ‖c.1 (u k)‖ * d j k) (r := fun j => dev u s (d j) (c :: l)) (A := (∑ k ∈ s, ‖c.1 (u k)‖) * (l.length * sizes u s l * y)) (B := sizes u s l * ((∑ k ∈ s, ‖c.1 (u k)‖) * y)) (by positivity) (by positivity) (fun j => dev_nonneg u s (d0 j) _) (fun j => by
        beta_reduce
        rw [dev]) (by
        simp only [mul_pow] at ih ⊢
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left ih (sq_nonneg _)) (by
        have := minks (a := fun k j => d j k) (g := fun k => ‖c.1 (u k)‖) y0 (fun k => norm_nonneg _) (fun k j => d0 j k) s h
        simp only [mul_pow] at this ⊢
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left this (sq_nonneg _))
    refine m.trans_eq ?_
    rw [sizes, List.length_cons]
    push_cast
    ring

/-- **The same for the parts of a mixture, in the mean square.** The squared lengths of the parts add up to one, and each hand has its values up to `y` in the mean square. -/
theorem hist {J : Type} [Fintype J] (u : κ → E) (s : Finset κ) (M : ℕ) {χ : J → Field κ W} (sum : ∑ j, ‖χ j‖ ^ 2 = 1) {w : J → κ → ℂ} (w1 : ∀ j k, ‖w j k‖ = 1) {y : ℝ} (y0 : 0 ≤ y) (goes : ∀ k ∈ s, ∑ j, ‖hand k (χ j) - w j k • χ j‖ ^ 2 ≤ y ^ 2) (l : List ((E →ₗ[ℂ] ℂ) × ℝ)) :
    ∑ j, ‖run (tcount f u s M) l (χ j) - run (read f u s M (w j)) l (χ j)‖ ^ 2 ≤ (sizes u s l * (l.length * y + l.length * (l.length + 1) / 2 * √(1 / M))) ^ 2 := by
  have S0 := sizes_nonneg u s l
  have m0 : 0 ≤ √(1 / (M : ℝ)) := Real.sqrt_nonneg _
  have m := mink (p := fun j => sizes u s l * (l.length * (l.length + 1) / 2 * √(1 / M)) * ‖χ j‖) (q := fun j => dev u s (fun k => ‖hand k (χ j) - w j k • χ j‖) l) (r := fun j => ‖run (tcount f u s M) l (χ j) - run (read f u s M (w j)) l (χ j)‖) (A := sizes u s l * (l.length * (l.length + 1) / 2 * √(1 / M))) (B := l.length * sizes u s l * y) (by positivity) (by positivity) (fun _ => norm_nonneg _) (fun j => tcounts_reads u s M (w1 j) (fun k _ => le_rfl) l) (by
      simp only [mul_pow, ← Finset.mul_sum, sum, mul_one, le_refl]) (dev_sq u s (d := fun j k => ‖hand k (χ j) - w j k • χ j‖) (fun j k => norm_nonneg _) y0 goes l)
  refine m.trans_eq ?_
  ring

omit [Countable κ] in
/-- A classical wave with strengths of at most one has at most the largest value. -/
theorem values_le (u : κ → E) (s : Finset κ) {a : κ → ℂ} (a1 : ∀ k, ‖a k‖ ≤ 1) (l : List ((E →ₗ[ℂ] ℂ) × ℝ)) : ‖values f u s a l‖ ≤ sizes u s l := by
  induction l with
  | nil => simp [values, sizes]
  | cons c l ih =>
    rw [values, sizes, norm_mul]
    refine mul_le_mul ?_ ih (norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    rw [picture, map_sum]
    refine norm_sum_le_of_le _ fun k _ => ?_
    rw [map_smul, smul_eq_mul, norm_mul, norm_mul, turn_norm, mul_one]
    exact mul_le_of_le_one_left (norm_nonneg _) (a1 k)

end counters

section cells
variable {κ : Type*} [Countable κ] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] {f : κ → ℝ} {E : Type*} [AddCommGroup E] [Module ℂ E]

/-- The numbers of quanta in the waves of `s`, with at most `M` counted. The waves of `s` are numbered. -/
noncomputable def cap (s : Finset κ) (M : ℕ) (n : κ →₀ ℕ) : Fin s.card → Fin (M + 1) := fun i => ⟨min (n (s.equivFin.symm i)) M, Nat.lt_succ_of_le (min_le_right _ _)⟩

open Classical in
/-- The same numbers, one for each wave. Outside of `s` it is zero. -/
noncomputable def spread (s : Finset κ) (M : ℕ) (μ : Fin s.card → Fin (M + 1)) (k : κ) : ℕ := if h : k ∈ s then (μ (s.equivFin ⟨k, h⟩) : ℕ) else 0

omit [Countable κ] in
theorem spread_le (s : Finset κ) (M : ℕ) (μ : Fin s.card → Fin (M + 1)) (k : κ) : spread s M μ k ≤ M := by
  rw [spread]
  split_ifs
  · exact Nat.lt_succ_iff.mp (μ _).2
  · exact Nat.zero_le _

omit [Countable κ] in
theorem spread_cap (s : Finset κ) (M : ℕ) (n : κ →₀ ℕ) {k : κ} (hk : k ∈ s) : spread s M (cap s M n) k = min (n k) M := by
  rw [spread, dif_pos hk]
  show min (n (s.equivFin.symm (s.equivFin ⟨k, hk⟩))) M = _
  rw [Equiv.symm_apply_apply]

/-- The part of a state with given numbers of quanta in the waves of `s`. -/
noncomputable def part (s : Finset κ) (M : ℕ) (μ : Fin s.card → Fin (M + 1)) : Field κ W →L[ℂ] Field κ W := weigh (fun n => if cap s M n = μ then 1 else 0) fun n => by
  show ‖(if cap s M n = μ then (1 : ℂ) else 0)‖ ≤ 1
  split_ifs <;> simp

omit [CompleteSpace W] in
theorem part_at (s : Finset κ) (M : ℕ) (μ : Fin s.card → Fin (M + 1)) (v : Field κ W) (n : κ →₀ ℕ) : part s M μ v n = if cap s M n = μ then v n else 0 := by
  rw [part, weigh_at]
  split_ifs <;> simp

omit [CompleteSpace W] in
/-- **The parts do not meet.** If a state is another one times a number that depends on the numbers of quanta only, its squared length is the sum over the parts. -/
theorem cells (s : Finset κ) (M : ℕ) (val : (Fin s.card → Fin (M + 1)) → ℂ) {a v : Field κ W} (h : ∀ n, a n = val (cap s M n) • v n) : ‖a‖ ^ 2 = ∑ μ, ‖val μ‖ ^ 2 * ‖part s M μ v‖ ^ 2 := by
  have i : ∀ μ, Integrable (fun n => ‖val μ‖ ^ 2 * ‖part s M μ v n‖ ^ 2) (Measure.count : Measure (κ →₀ ℕ)) := fun μ => (Lp.memLp (part s M μ v)).norm.integrable_sq.const_mul _
  have e : ∀ μ, ‖val μ‖ ^ 2 * ‖part s M μ v‖ ^ 2 = ∫ n, ‖val μ‖ ^ 2 * ‖part s M μ v n‖ ^ 2 ∂Measure.count := fun μ => by rw [size_at, integral_const_mul]
  rw [size_at, Finset.sum_congr rfl fun μ _ => e μ, ← integral_finset_sum _ fun μ _ => i μ]
  refine integral_congr_ae (Filter.Eventually.of_forall fun n => ?_)
  show ‖a n‖ ^ 2 = ∑ μ, ‖val μ‖ ^ 2 * ‖part s M μ v n‖ ^ 2
  rw [h, norm_smul, mul_pow, Finset.sum_eq_single (cap s M n) (fun μ _ hμ => by rw [part_at, if_neg (Ne.symm hμ), norm_zero]; ring) (fun h => absurd (Finset.mem_univ _) h), part_at, if_pos rfl]

omit [CompleteSpace W] in
/-- At each pattern, the counter of a history multiplies by the value of a classical wave. Its strengths are the roots of the numbers of quanta of this pattern, and its phases are those of the history. -/
theorem read_at (u : κ → E) (s : Finset κ) (M : ℕ) (w : κ → ℂ) (c : (E →ₗ[ℂ] ℂ) × ℝ) (v : Field κ W) (n : κ →₀ ℕ) : read f u s M w c v n = c.1 (picture u (fun k => -f k) (fun k => (√(spread s M (cap s M n) k / M) : ℂ) * w k) s c.2) • v n := by
  rw [read, ContinuousLinearMap.sum_apply, at_sum, picture, map_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [ContinuousLinearMap.smul_apply, at_smul, dim_at, smul_smul, map_smul, smul_eq_mul, spread_cap s M n hk, root]
  congr 1
  ring

omit [CompleteSpace W] in
theorem reads_at (u : κ → E) (s : Finset κ) (M : ℕ) (w : κ → ℂ) (l : List ((E →ₗ[ℂ] ℂ) × ℝ)) (v : Field κ W) (n : κ →₀ ℕ) : run (read f u s M w) l v n = values f u s (fun k => (√(spread s M (cap s M n) k / M) : ℂ) * w k) l • v n := by
  induction l with
  | nil => rw [run, values, ContinuousLinearMap.one_apply, one_smul]
  | cons c l ih => rw [run, ContinuousLinearMap.mul_apply, read_at, ih, values, smul_smul]

end cells

section main
variable {κ : Type*} [Countable κ] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] {f : κ → ℝ} {E : Type*} [AddCommGroup E] [Module ℂ E]

/-- Chances that are near in the mean square have nearly the same sum. -/
theorem near_sq {V : Type*} [NormedAddCommGroup V] {J : Type*} [Fintype J] {a b : J → V} {n : J → ℝ} {C D : ℝ} (C0 : 0 ≤ C) (D0 : 0 ≤ D) (n0 : ∀ j, 0 ≤ n j) (sum : ∑ j, n j ^ 2 = 1) (ha : ∀ j, ‖a j‖ ≤ C * n j) (hb : ∀ j, ‖b j‖ ≤ C * n j) (g : ∑ j, ‖a j - b j‖ ^ 2 ≤ D ^ 2) : |∑ j, ‖a j‖ ^ 2 - ∑ j, ‖b j‖ ^ 2| ≤ 2 * C * D := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have each : ∀ j, |‖a j‖ ^ 2 - ‖b j‖ ^ 2| ≤ 2 * C * (n j * ‖a j - b j‖) := fun j => by
    have h1 := abs_norm_sub_norm_le (a j) (b j)
    have := n0 j
    rw [sq_sub_sq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖a j‖ + ‖b j‖)]
    calc _ ≤ (C * n j + C * n j) * ‖a j - b j‖ := mul_le_mul (add_le_add (ha j) (hb j)) h1 (abs_nonneg _) (by positivity)
      _ = _ := by ring
  refine (Finset.sum_le_sum fun j _ => each j).trans ?_
  rw [← Finset.mul_sum]
  have c := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ n fun j => ‖a j - b j‖
  rw [sum, Real.sqrt_one, one_mul] at c
  have d := Real.sqrt_le_sqrt g
  rw [Real.sqrt_sq D0] at d
  exact mul_le_mul_of_nonneg_left (c.trans d) (by positivity)

/-- Steps of the reversed hands put in at most `L` quanta for each wave. -/
theorem puts [DecidableEq κ] {L : ℕ} {s : Finset κ} {Y : Field κ W →L[ℂ] Field κ W} (hY : Word (fun k => adjoint (hand k)) L s Y) : ∃ q : κ →₀ ℕ, q ≤ all s L ∧ Y = adjoint (take q) := by
  induction hY with
  | none =>
    refine ⟨0, zero_le _, ?_⟩
    have z : take (W := W) (0 : κ →₀ ℕ) = 1 := ContinuousLinearMap.ext fun f => same fun n => by rw [take_at, add_zero]; rfl
    rw [z]
    exact star_one _ |>.symm
  | @more s k l Y hk hl _ ih =>
    obtain ⟨q, hq, rfl⟩ := ih
    refine ⟨q + Finsupp.single k l, ?_, ?_⟩
    · rw [all, Finset.sum_insert hk, add_comm]
      exact add_le_add (Finsupp.single_le_single.mpr hl.le) hq
    · have p : adjoint (hand (W := W) k) ^ l = adjoint (hand k ^ l) := (star_pow _ _).symm
      rw [p, hand_pow, ← take_add]
      exact (star_mul _ _).symm

/-- **The comparison for a field, with the number of steps in sight.** It is `Counters.mix` with two changes: the hands are sharp up to `4 / L` in the mean square, and the mixture shows what `Φ` shows for everything that does not notice at most `L` quanta that are put into each wave of `s`. -/
theorem mixed [DecidableEq κ] (s : Finset κ) {Φ : Field κ W} (one : ‖Φ‖ = 1) {L : ℕ} (hL : L ≠ 0) : ∃ (J : Type) (_ : Fintype J) (χ : J → Field κ W) (w : J → κ → ℂ), (∀ j k, ‖w j k‖ = 1) ∧ ∑ j, ‖χ j‖ ^ 2 = 1 ∧ (∀ k ∈ s, ∑ j, ‖hand (W := W) k (χ j) - w j k • χ j‖ ^ 2 ≤ 4 / L) ∧
    ∀ (A : Field κ W →L[ℂ] Field κ W) (a r : ℝ), (∀ p ≤ all s L, |‖A (adjoint (take (W := W) p) Φ)‖ ^ 2 - a| ≤ r) → |∑ j, ‖A (χ j)‖ ^ 2 - a| ≤ r := by
  obtain ⟨J, i, χ, z, z1, -, -, near, seen⟩ := compared (p := fun _ => (1 : Field κ W →L[ℂ] Field κ W)) (q := fun k => adjoint (hand (W := W) k)) (fun k => Anyclocks.single (back_less k)) (fun j k => by
    rw [Anyclocks.alone, Anyclocks.alone]
    exact backs_com j k) hL Φ s
  simp only [Anyclocks.alone, one, one_pow, mul_one] at near seen
  have re : ∀ (A : Field κ W →L[ℂ] Field κ W) v, ⟪A v, A v⟫_ℂ = ((‖A v‖ ^ 2 : ℝ) : ℂ) := fun A v => by rw [inner_self_eq_norm_sq_to_K]; norm_cast
  have shows : ∀ (A : Field κ W →L[ℂ] Field κ W) (a r : ℝ), (∀ p ≤ all s L, |‖A (adjoint (take (W := W) p) Φ)‖ ^ 2 - a| ≤ r) → |∑ j, ‖A (χ j)‖ ^ 2 - a| ≤ r := fun A a r h => by
    have := seen A A a r fun Y hY => by
      obtain ⟨p, hp, rfl⟩ := puts hY
      rw [re, ← Complex.ofReal_sub, Complex.norm_real]
      exact h p hp
    simp only [re] at this
    rwa [← Complex.ofReal_sum, ← Complex.ofReal_sub, Complex.norm_real] at this
  refine ⟨J, i, χ, fun j k => conj (z j k), fun j k => by rw [RCLike.norm_conj, z1], ?_, fun k hk => ?_, shows⟩
  · have := shows 1 1 0 fun p _ => by rw [ContinuousLinearMap.one_apply, put_norm, one]; simp
    exact sub_eq_zero.mp (abs_nonpos_iff.mp this)
  · have m : ∀ j, ‖hand (W := W) k (χ j) - conj (z j k) • χ j‖ ≤ ‖adjoint (hand (W := W) k) (χ j) - z j k • χ j‖ := fun j => mirror (V := Field κ W) (a := hand (W := W) k) (hand_less k) (hand_full k) (χ j) (z1 j k)
    exact (Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (m j) 2).trans (near k hk)

/-- **The counts in the state `Φ` are those of a classical wave picked at random.** There is one finite family of classical waves with weights `c j`. The weights are not negative and their sum is one. The wave `j` has in the standing wave `k` the strength `√(ν j k / M)`, with a whole number `ν j k ≤ M`, and the phase `w j k`. Take any list of at most `N` counts with the true strengths, at any places and times, for any shapes `u` of the waves. The chance of all these counts together is the average, over the family, of the product of the squared values of the wave at these places and times, up to `e` in units of the largest value. -/
def Random (E : Type*) [AddCommGroup E] [Module ℂ E] (f : κ → ℝ) (s : Finset κ) (M N : ℕ) (Φ : Field κ W) (e : ℝ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (c : J → ℝ) (ν : J → κ → ℕ) (w : J → κ → ℂ), (∀ j, 0 ≤ c j) ∧ (∀ j k, ν j k ≤ M) ∧ (∀ j k, ‖w j k‖ = 1) ∧ ∑ j, c j = 1 ∧
    ∀ (u : κ → E) (l : List ((E →ₗ[ℂ] ℂ) × ℝ)), l.length ≤ N → |‖tcounts f u s M l Φ‖ ^ 2 - ∑ j, c j * ‖values f u s (fun k => (√(ν j k / M) : ℂ) * w j k) l‖ ^ 2| ≤ e * sizes u s l ^ 2

/-- **The same with the number `L` of steps of the comparison in sight.** Putting in up to `L` quanta costs `2 √(L / M)` for each count. The phases are sharp up to `2 / √L`, which costs `4 / √L` for each count. The counts change the numbers of quanta, which costs `N (N + 1) / √M`. -/
theorem with_steps [DecidableEq κ] (E : Type*) [AddCommGroup E] [Module ℂ E] (f : κ → ℝ) (s : Finset κ) {Φ : Field κ W} (one : ‖Φ‖ = 1) (M N : ℕ) {L : ℕ} (hL : L ≠ 0) : Random E f s M N Φ (2 * N * √(L / M) + 4 * N / √L + N * (N + 1) / √M) := by
  classical
  obtain ⟨J, _, χ, w, w1, sum, goes, shows⟩ := mixed (W := W) s one hL
  have L0 : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero hL
  have y2 : (4 : ℝ) / L = (2 / √L) ^ 2 := by
    rw [div_pow, Real.sq_sqrt L0.le]
    norm_num
  have mass : ∀ j, ∑ μ, ‖part s M μ (χ j)‖ ^ 2 = ‖χ j‖ ^ 2 := fun j => by
    have := cells s M (fun _ => 1) (a := χ j) (v := χ j) fun n => (one_smul _ _).symm
    simpa using this.symm
  refine ⟨J × (Fin s.card → Fin (M + 1)), inferInstance, fun p => ‖part s M p.2 (χ p.1)‖ ^ 2, fun p => spread s M p.2, fun p => w p.1, fun p => sq_nonneg _, fun p k => spread_le s M p.2 k, fun p k => w1 p.1 k, ?_, fun u l hl => ?_⟩
  · simp only [Fintype.sum_prod_type]
    rw [← sum]
    exact Finset.sum_congr rfl fun j _ => mass j
  have val : ∑ p : J × (Fin s.card → Fin (M + 1)), ‖part s M p.2 (χ p.1)‖ ^ 2 * ‖values f u s (fun k => (√(spread s M p.2 k / M) : ℂ) * w p.1 k) l‖ ^ 2 = ∑ j, ‖run (read f u s M (w j)) l (χ j)‖ ^ 2 := by
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [cells s M (fun μ => values f u s (fun k => (√(spread s M μ k / M) : ℂ) * w j k) l) (a := run (read f u s M (w j)) l (χ j)) (v := χ j) fun n => reads_at u s M (w j) l (χ j) n]
    exact Finset.sum_congr rfl fun μ _ => mul_comm _ _
  rw [tcounts]
  refine (congrArg (fun z => |‖run (tcount f u s M) l Φ‖ ^ 2 - z|) val).trans_le ?_
  have C0 := sizes_nonneg u s l
  have a := shows (run (tcount (W := W) f u s M) l) (‖run (tcount (W := W) f u s M) l Φ‖ ^ 2) (2 * l.length * √(L / M) * sizes u s l ^ 2) fun p hp => after_put u s M one l hp
  have g := hist (f := f) u s M sum w1 (by positivity : (0 : ℝ) ≤ 2 / √L) (fun k hk => (goes k hk).trans_eq y2) l
  have b := near_sq (a := fun j => run (tcount f u s M) l (χ j)) (b := fun j => run (read f u s M (w j)) l (χ j)) (n := fun j => ‖χ j‖) C0 (by positivity) (fun _ => norm_nonneg _) sum (fun j => run_small (tcount_small u s M) l (χ j)) (fun j => run_small (read_small u s M (w1 j)) l (χ j)) g
  have tri := abs_sub_le (‖run (tcount f u s M) l Φ‖ ^ 2) (∑ j, ‖run (tcount f u s M) l (χ j)‖ ^ 2) (∑ j, ‖run (read f u s M (w j)) l (χ j)‖ ^ 2)
  rw [abs_sub_comm] at a
  have lN : (l.length : ℝ) ≤ N := by exact_mod_cast hl
  have e2 : √(1 / (M : ℝ)) = 1 / √M := by rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
  have b1 : 2 * l.length * √(L / M) * sizes u s l ^ 2 ≤ 2 * N * √(L / M) * sizes u s l ^ 2 := by gcongr
  have b2 : 2 * sizes u s l * (sizes u s l * (l.length * (2 / √L) + l.length * (l.length + 1) / 2 * √(1 / M))) ≤ 2 * sizes u s l * (sizes u s l * (N * (2 / √L) + N * (N + 1) / 2 * √(1 / M))) := by gcongr
  calc _ ≤ _ := tri
    _ ≤ 2 * N * √(L / M) * sizes u s l ^ 2 + 2 * sizes u s l * (sizes u s l * (N * (2 / √L) + N * (N + 1) / 2 * √(1 / M))) := by linarith
    _ = _ := by rw [e2]; ring

/-- An error of one or more is no claim: both chances lie between zero and the largest value. -/
theorem coarse {s : Finset κ} {M N : ℕ} {Φ : Field κ W} {e e' : ℝ} (h : Random E f s M N Φ e) (one : ‖Φ‖ = 1) (big : 1 ≤ e') : Random E f s M N Φ e' := by
  obtain ⟨J, i, c, ν, w, c0, νM, w1, sum, -⟩ := h
  refine ⟨J, i, c, ν, w, c0, νM, w1, sum, fun u l _ => ?_⟩
  rw [tcounts]
  have a : ‖run (tcount f u s M) l Φ‖ ^ 2 ≤ sizes u s l ^ 2 := by
    have := run_small (tcount_small (W := W) (f := f) u s M) l Φ
    rw [one, mul_one] at this
    exact pow_le_pow_left₀ (norm_nonneg _) this 2
  have b : ∑ j, c j * ‖values f u s (fun k => (√(ν j k / M) : ℂ) * w j k) l‖ ^ 2 ≤ sizes u s l ^ 2 := by
    calc _ ≤ ∑ j, c j * sizes u s l ^ 2 := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (values_le u s (fun k => by
          rw [norm_mul, w1, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
          exact Real.sqrt_le_one.mpr (div_le_one_of_le₀ (by exact_mod_cast νM j k) (Nat.cast_nonneg M))) l) 2) (c0 j)
      _ = _ := by rw [← Finset.sum_mul, sum, one_mul]
  have b0 : 0 ≤ ∑ j, c j * ‖values f u s (fun k => (√(ν j k / M) : ℂ) * w j k) l‖ ^ 2 := Finset.sum_nonneg fun j _ => mul_nonneg (c0 j) (sq_nonneg _)
  have t : sizes u s l ^ 2 ≤ e' * sizes u s l ^ 2 := le_mul_of_one_le_left (sq_nonneg _) big
  have a0 := sq_nonneg ‖run (tcount f u s M) l Φ‖
  rw [abs_le]
  constructor <;> linarith

/-- **For counters with the true strengths, every state of a field is a classical wave picked at random.** The universe is a field and any rest, and `Φ` is any state of length one. No quanta are needed, and `Φ` need not be a state that never changes. The counters use the lowering operators in units of `√M`, with numbers of quanta above `M` counted as `M`. Then the chance of every list of at most `N` counts, at any places and times, is that of a classical wave picked at random from one family, in the sense of `Random`. The strengths of the wave are roots of numbers of quanta and are random too. The error is at most `8 N` divided by the fourth root of `M`, in units of the largest value. How large is a chance in these units? If each used wave has about `M / d` quanta, a count at a place where `n` waves are equally strong has a chance of about `1 / (d n)`, and a list of `N` counts about `(1 / (d n)) ^ N`. So the error is small against the chance only if `M` is much larger than `(8 N) ^ 4 (d n) ^ (4 N)`. -/
theorem true_counters [DecidableEq κ] (E : Type*) [AddCommGroup E] [Module ℂ E] (f : κ → ℝ) (s : Finset κ) {Φ : Field κ W} (one : ‖Φ‖ = 1) (N : ℕ) {M : ℕ} (hM : M ≠ 0) : Random E f s M N Φ (8 * N / √√M) := by
  have M1 : (1 : ℝ) ≤ M := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hM
  obtain ⟨q, hq⟩ : ∃ q, q = √(M : ℝ) := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = √q := ⟨_, rfl⟩
  have q1 : 1 ≤ q := by rw [hq]; exact Real.one_le_sqrt.mpr M1
  have r1 : 1 ≤ r := by rw [hr]; exact Real.one_le_sqrt.mpr q1
  have q2 : q ^ 2 = M := by rw [hq]; exact Real.sq_sqrt (Nat.cast_nonneg _)
  have r2 : r ^ 2 = q := by rw [hr]; exact Real.sq_sqrt (by linarith)
  have L1 : ⌈q⌉₊ ≠ 0 := (Nat.ceil_pos.mpr (by linarith)).ne'
  have h := with_steps E f s one M N L1
  rw [← hq, ← hr]
  rw [← hq] at h
  by_cases big : r ≤ 8 * N
  · exact coarse h one (by rw [le_div_iff₀ (by linarith)]; linarith)
  · push_neg at big
    obtain ⟨J, i, c, ν, w, c0, νM, w1, sum, hh⟩ := h
    refine ⟨J, i, c, ν, w, c0, νM, w1, sum, fun u l hl => (hh u l hl).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))⟩
    have lo : q ≤ (⌈q⌉₊ : ℝ) := Nat.le_ceil _
    have hi : (⌈q⌉₊ : ℝ) < q + 1 := Nat.ceil_lt_add_one (by linarith)
    have r0 : 0 < r := by linarith
    have N0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have t1 : √((⌈q⌉₊ : ℝ) / M) ≤ 3 / (2 * r) := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      rw [div_pow, mul_pow, r2, ← q2, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have t2 : 4 * (N : ℝ) / √(⌈q⌉₊ : ℝ) ≤ 4 * N / r := div_le_div_of_nonneg_left (by positivity) r0 (by rw [hr]; exact Real.sqrt_le_sqrt lo)
    have t3 : (N : ℝ) * (N + 1) / q ≤ N / (4 * r) := by
      rw [← r2, div_le_div_iff₀ (by positivity) (by positivity)]
      rcases Nat.eq_zero_or_pos N with rfl | hN
      · simp
      · have N1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
        have k : 4 * ((N : ℝ) + 1) ≤ r := by linarith
        have := mul_le_mul_of_nonneg_left k (mul_nonneg N0 r0.le)
        linarith
    have z0 : 0 ≤ (N : ℝ) / r := div_nonneg N0 r0.le
    have s1 : 2 * (N : ℝ) * √((⌈q⌉₊ : ℝ) / M) ≤ 3 * (N / r) := by
      calc _ ≤ 2 * (N : ℝ) * (3 / (2 * r)) := by gcongr
        _ = _ := by field_simp
    have s2 : 4 * (N : ℝ) / r = 4 * (N / r) := by ring
    have s3 : (N : ℝ) / (4 * r) = (1 / 4) * (N / r) := by field_simp
    have s4 : 8 * (N : ℝ) / r = 8 * (N / r) := by ring
    linarith

end main

section textbook
variable {κ : Type*} [Countable κ] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] {f : κ → ℝ} {E : Type*} [AddCommGroup E] [Module ℂ E]

/-- **The lowering operator of the textbooks, divided by `√M`**, for any function of the pattern: `(a φ) n = √(n k + 1) φ (n + one quantum in k)`. It has no largest value, so it is not an operator on all states. -/
noncomputable def lowers (k : κ) (M : ℕ) (φ : (κ →₀ ℕ) → W) (n : κ →₀ ℕ) : W := (√((n k + 1 : ℕ) / M) : ℂ) • φ (n + Finsupp.single k 1)

/-- A counter that uses it. -/
noncomputable def truecount (f : κ → ℝ) (u : κ → E) (s : Finset κ) (M : ℕ) (c : (E →ₗ[ℂ] ℂ) × ℝ) (φ : (κ →₀ ℕ) → W) (n : κ →₀ ℕ) : W := ∑ k ∈ s, (c.1 (u k) * turn (-f k * c.2)) • lowers k M φ n

/-- A list of such counts. -/
noncomputable def truecounts (f : κ → ℝ) (u : κ → E) (s : Finset κ) (M : ℕ) : List ((E →ₗ[ℂ] ℂ) × ℝ) → ((κ →₀ ℕ) → W) → (κ →₀ ℕ) → W
  | [], φ => φ
  | c :: l, φ => truecount f u s M c (truecounts f u s M l φ)

/-- No wave of `s` has more than `M` quanta. -/
def Few (s : Finset κ) (M : ℕ) (φ : (κ →₀ ℕ) → W) : Prop := ∀ n, (∃ k ∈ s, M < n k) → φ n = 0

theorem strong_true {s : Finset κ} {M : ℕ} {v : Field κ W} (few : Few s M ⇑v) {k : κ} (hk : k ∈ s) (n : κ →₀ ℕ) : strong k M v n = lowers k M ⇑v n := by
  rw [strong_at, lowers]
  by_cases h : n k + 1 ≤ M
  · rw [root, min_eq_left h]
  · rw [few (n + Finsupp.single k 1) ⟨k, hk, by rw [Finsupp.add_apply, Finsupp.single_eq_same]; omega⟩, smul_zero, smul_zero]

theorem strong_few {s : Finset κ} {M : ℕ} {v : Field κ W} (few : Few s M ⇑v) (k : κ) : Few s M ⇑(strong k M v) := by
  rintro n ⟨i, hi, hn⟩
  rw [strong_at, few (n + Finsupp.single k 1) ⟨i, hi, by rw [Finsupp.add_apply]; omega⟩, smul_zero]

theorem tcount_true (f : κ → ℝ) (u : κ → E) {s : Finset κ} {M : ℕ} {v : Field κ W} (few : Few s M ⇑v) (c : (E →ₗ[ℂ] ℂ) × ℝ) : ⇑(tcount f u s M c v) = truecount f u s M c ⇑v ∧ Few s M ⇑(tcount f u s M c v) := by
  have val : ∀ n, tcount f u s M c v n = ∑ k ∈ s, (c.1 (u k) * turn (-f k * c.2)) • strong k M v n := fun n => by
    rw [tcount, ContinuousLinearMap.sum_apply, at_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [ContinuousLinearMap.smul_apply, at_smul]
  refine ⟨funext fun n => ?_, fun n hn => ?_⟩
  · rw [val, truecount]
    exact Finset.sum_congr rfl fun k hk => by rw [strong_true few hk]
  · rw [val]
    exact Finset.sum_eq_zero fun k _ => by rw [strong_few few k n hn, smul_zero]

/-- **If no used wave has more than `M` quanta, the counts are those of the textbooks**, with the lowering operators divided by `√M`. -/
theorem tcounts_true (f : κ → ℝ) (u : κ → E) {s : Finset κ} {M : ℕ} {v : Field κ W} (few : Few s M ⇑v) (l : List ((E →ₗ[ℂ] ℂ) × ℝ)) : ⇑(tcounts f u s M l v) = truecounts f u s M l ⇑v ∧ Few s M ⇑(tcounts f u s M l v) := by
  rw [tcounts]
  induction l with
  | nil => exact ⟨by rw [run, truecounts, ContinuousLinearMap.one_apply], by rw [run, ContinuousLinearMap.one_apply]; exact few⟩
  | cons c l ih =>
    have := tcount_true f u ih.2 c
    rw [run, ContinuousLinearMap.mul_apply, truecounts, ← ih.1]
    exact this

end textbook

section level
variable {κ : Type*} [Countable κ] {f : κ → ℝ} {E : Type*} [AddCommGroup E] [Module ℂ E]

omit [Countable κ] in
/-- The quanta of one wave have at most the whole energy, if no frequency is negative. -/
theorem energy_ge (pos : ∀ k, 0 ≤ f k) (n : κ →₀ ℕ) (k : κ) : n k * f k ≤ energy f n := by
  rw [energy, Finsupp.sum]
  by_cases hk : k ∈ n.support
  · exact Finset.single_le_sum (f := fun i => (n i : ℝ) * f i) (fun i _ => mul_nonneg (Nat.cast_nonneg _) (pos i)) hk
  · rw [Finsupp.notMem_support_iff.mp hk, Nat.cast_zero, zero_mul]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (pos i)

/-- In a state with the energy `e`, a wave for which `M + 1` quanta have more energy than `e` has at most `M` quanta. -/
theorem level_few (pos : ∀ k, 0 ≤ f k) {s : Finset κ} {e : ℝ} {M : ℕ} (few : ∀ k ∈ s, e < f k * (M + 1)) {v : Field κ ℂ} (hv : v ∈ shell (alone f) e) : Few s M ⇑v := by
  rintro n ⟨k, hk, hn⟩
  by_contra c
  have en := in_shell.mp hv n c
  have a := energy_ge pos n k
  have b : ((M : ℝ) + 1) ≤ n k := by exact_mod_cast hn
  have := mul_le_mul_of_nonneg_left b (pos k)
  have := few k hk
  linarith

/-- **Every state of one energy of a field alone.** The field has any frequencies that are not negative, and there is nothing else. The waves of `s` have frequencies of at least `m`, and the energy is `e ≥ m`. Then no wave of `s` can have more than `M = ⌊e / m⌋` quanta. Take any state of length one with the energy `e`. Its counts are those of the textbooks, with the lowering operators divided by `√M`. And every list of at most `N` counts has the chance that a classical wave gives that is picked at random, in the sense of `true_counters`, up to `8 N` divided by the fourth root of `M`. There are no exceptions among the states, and the error goes to zero if the energy goes up. The chances themselves are small in these units: if the energy is spread evenly over `d` waves and the used waves have frequencies near `m`, a count at a place where `n` waves are equally strong has a chance of about `1 / (d n)`, and a list of `N` counts about `(1 / (d n)) ^ N`. So `e / m` has to be much larger than `(8 N) ^ 4 (d n) ^ (4 N)`. -/
theorem level_counters [DecidableEq κ] (E : Type*) [AddCommGroup E] [Module ℂ E] (pos : ∀ k, 0 ≤ f k) (s : Finset κ) {m : ℝ} (m0 : 0 < m) (low : ∀ k ∈ s, m ≤ f k) {e : ℝ} (big : m ≤ e) (N : ℕ) {v : Field κ ℂ} (hv : v ∈ shell (alone f) e) (one : ‖v‖ = 1) :
    (∀ (u : κ → E) (l : List ((E →ₗ[ℂ] ℂ) × ℝ)), ⇑(tcounts f u s ⌊e / m⌋₊ l v) = truecounts f u s ⌊e / m⌋₊ l ⇑v) ∧ Random E f s ⌊e / m⌋₊ N v (8 * N / √√(⌊e / m⌋₊ : ℝ)) := by
  have few : ∀ k ∈ s, e < f k * ((⌊e / m⌋₊ : ℝ) + 1) := fun k hk => by
    have a := Nat.lt_floor_add_one (e / m)
    rw [div_lt_iff₀ m0] at a
    have b := mul_le_mul_of_nonneg_right (low k hk) (by positivity : (0 : ℝ) ≤ (⌊e / m⌋₊ : ℝ) + 1)
    linarith
  exact ⟨fun u l => (tcounts_true f u (level_few pos few hv) l).1, true_counters E f s one N (Nat.floor_pos.mpr ((one_le_div m0).mpr big)).ne'⟩

end level

section mean
variable {κ : Type*} [Countable κ] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] {f : κ → ℝ} {E : Type*} [AddCommGroup E] [Module ℂ E]

omit [CompleteSpace W] in
theorem dim_law (R : ℝ → W ≃ₗᵢ[ℂ] W) (k : κ) (M : ℕ) (t : ℝ) (v : Field κ W) : dim k M (law f R t v) = law f R t (dim k M v) := by
  refine same fun n => ?_
  rw [dim_at, law, swing_at, swing_at, dim_at, map_smul, smul_comm]

/-- **The law turns the lowering operator of a wave at the rate of this wave.** -/
theorem strong_ticks (R : ℝ → W ≃ₗᵢ[ℂ] W) (k : κ) (M : ℕ) (t : ℝ) (v : Field κ W) : strong k M (law f R t v) = turn (-f k * t) • law f R t (strong k M v) := by
  have := take_ticks (w := f) (W := W) R (Finsupp.single k 1) t (dim k M v)
  rw [energy_one, Nat.cast_one, one_mul] at this
  rw [strong, ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, dim_law, hand_take, this]

/-- **The time of a count.** A count at the time zero, after the law has acted for the time `t`, is the count at the time `t` before it. -/
theorem tcount_moves (R : ℝ → W ≃ₗᵢ[ℂ] W) (u : κ → E) (s : Finset κ) (M : ℕ) (a : E →ₗ[ℂ] ℂ) (t : ℝ) (v : Field κ W) : tcount f u s M (a, 0) (law f R t v) = law f R t (tcount f u s M (a, t) v) := by
  rw [tcount, tcount, ContinuousLinearMap.sum_apply, ContinuousLinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have z : turn (-f k * 0) = 1 := by simp [turn]
  rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, strong_ticks, map_smul, smul_smul, z, mul_one]

/-- **In a history the mean of the true field is a classical wave that moves.** Take a state `ψ` of length one in which the hand of each wave `k` of `s` has the value `w k` up to `y`, as the histories of `Anyroom.any_room` have it by `Anyroom.mirror`. Let it follow the law. The field at a place is made with the lowering operators in units of `√M` and their reverses. Its mean at the time `t` is exactly twice the real part of a classical wave with fixed numbers `m k`. The wave obeys the wave equation of the room. And it is not zero: `m k` is the phase `w k` times the mean strength of the wave `k` in `ψ`, up to `y + 1 / √M`. -/
theorem true_mean (R : ℝ → W ≃ₗᵢ[ℂ] W) (u : κ → E) (s : Finset κ) (M : ℕ) {ψ : Field κ W} (one : ‖ψ‖ = 1) {w : κ → ℂ} {y : ℝ} (goes : ∀ k ∈ s, ‖hand k ψ - w k • ψ‖ ≤ y) (A : E →ₗ[ℂ] E) (stands : ∀ i ∈ s, A (u i) = (-(f i : ℂ) ^ 2) • u i) (at_ : E →ₗ[ℂ] ℂ) :
    ∃ m : κ → ℂ, (∀ k ∈ s, ‖m k - ⟪ψ, dim k M ψ⟫_ℂ * w k‖ ≤ y + √(1 / M)) ∧ (∀ t, ⟪law f R t ψ, field (fun k => strong (W := W) k M) u s at_ (law f R t ψ)⟫_ℂ = ((2 * (at_ (picture u (fun k => -f k) m s t)).re : ℝ) : ℂ)) ∧
      ∀ t, ∃ speed : ℝ → ℂ, (∀ t, HasDerivAt (fun t => at_ (picture u (fun k => -f k) m s t)) (speed t) t) ∧ HasDerivAt speed (at_ (A (picture u (fun k => -f k) m s t))) t := by
  refine ⟨fun k => ⟪ψ, strong k M ψ⟫_ℂ, fun k hk => ?_, fun t => ?_, fun t => follows A (fun i hi => by rw [stands i hi]; congr 1; push_cast; ring) _ at_ t⟩
  · have e : ⟪ψ, strong k M ψ⟫_ℂ - ⟪ψ, dim k M ψ⟫_ℂ * w k = ⟪ψ, (hand k (dim k M ψ) - dim k M (hand k ψ)) + dim k M (hand k ψ - w k • ψ)⟫_ℂ := by
      rw [strong, ContinuousLinearMap.mul_apply, map_sub, map_smul, sub_add_sub_cancel, inner_sub_right, inner_smul_right, mul_comm]
    have a := hand_dim k k M ψ
    rw [one, mul_one] at a
    have b := (dim_small k M (hand k ψ - w k • ψ)).trans (goes k hk)
    show ‖⟪ψ, strong k M ψ⟫_ℂ - ⟪ψ, dim k M ψ⟫_ℂ * w k‖ ≤ _
    rw [e]
    refine (norm_inner_le_norm _ _).trans ?_
    rw [one, one_mul]
    exact (norm_add_le _ _).trans (by linarith)
  · have key : ∀ i, ⟪law f R t ψ, strong i M (law f R t ψ)⟫_ℂ = turn (-f i * t) * ⟪ψ, strong i M ψ⟫_ℂ := fun i => by rw [strong_ticks, inner_smul_right, LinearIsometryEquiv.inner_map_map]
    have val : at_ (picture u (fun k => -f k) (fun k => ⟪ψ, strong k M ψ⟫_ℂ) s t) = ∑ i ∈ s, at_ (u i) * (turn (-f i * t) * ⟪ψ, strong i M ψ⟫_ℂ) := by
      rw [picture, map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]; ring
    have re : ((2 * (at_ (picture u (fun k => -f k) (fun k => ⟪ψ, strong k M ψ⟫_ℂ) s t)).re : ℝ) : ℂ) = ∑ i ∈ s, (at_ (u i) * (turn (-f i * t) * ⟪ψ, strong i M ψ⟫_ℂ) + conj (at_ (u i) * (turn (-f i * t) * ⟪ψ, strong i M ψ⟫_ℂ))) := by
      rw [Finset.sum_add_distrib, ← map_sum, ← val, Complex.add_conj]
    rw [re, field, ContinuousLinearMap.sum_apply, inner_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ContinuousLinearMap.add_apply, inner_add_right, adjoint_inner_right, ← inner_conj_symm ((at_ (u i) • strong i M) (law f R t ψ)) (law f R t ψ), ContinuousLinearMap.smul_apply, inner_smul_right, key]

end mean

#print axioms at_sub
#print axioms at_zero
#print axioms at_sum
#print axioms norm_le_at
#print axioms size_at
#print axioms weigh_mem
#print axioms weigh_at
#print axioms weigh_small
#print axioms sqrt_add_le
#print axioms root_nonneg
#print axioms root_le_one
#print axioms root_norm
#print axioms root_step
#print axioms dim_at
#print axioms dim_small
#print axioms strong_at
#print axioms hand_small
#print axioms strong_small
#print axioms take_dim
#print axioms hand_dim
#print axioms put_at
#print axioms put_none
#print axioms put_dim
#print axioms dim_whole
#print axioms put_strong
#print axioms run_small
#print axioms run_swap
#print axioms tcount_small
#print axioms read_small
#print axioms hand_read
#print axioms put_tcount
#print axioms all_le
#print axioms after_put
#print axioms tcount_read
#print axioms dev_nonneg
#print axioms tcounts_reads
#print axioms dev_sq
#print axioms hist
#print axioms values_le
#print axioms spread_le
#print axioms spread_cap
#print axioms part_at
#print axioms cells
#print axioms read_at
#print axioms reads_at
#print axioms near_sq
#print axioms puts
#print axioms mixed
#print axioms with_steps
#print axioms coarse
#print axioms true_counters
#print axioms strong_true
#print axioms strong_few
#print axioms tcount_true
#print axioms tcounts_true
#print axioms energy_ge
#print axioms level_few
#print axioms level_counters
#print axioms dim_law
#print axioms strong_ticks
#print axioms tcount_moves
#print axioms true_mean
end Truecounts
