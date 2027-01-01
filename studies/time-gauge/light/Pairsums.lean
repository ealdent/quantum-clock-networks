import Asklight

/- **Counting with quanta on true states.** A state gives a vector `Φ n` of the matter to every pattern `n` of quanta. `up k` puts a quantum into the wave `k`, and `down k` takes one out, both with the true roots of light. These maps have no bound. So a state is called `Tame` if every power of the number of its quanta has a finite mean. For tame states all sums here converge, and one can count as usual: `up k` can be moved to the other side of an overlap as `down k` (`pair_move`), and the two orders of `down k` and `up k` differ by the state itself (`down_up`). -/
namespace Pairsums
open scoped InnerProductSpace ComplexConjugate
open ContinuousLinearMap
open Asklight (acts total raise_one raised not_raised)

variable {κ : Type*} {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- One quantum more in the wave `k`. -/
noncomputable def up (k : κ) : ((κ →₀ ℕ) → W) →ₗ[ℂ] ((κ →₀ ℕ) → W) where
  toFun Φ n := (√(n k) : ℂ) • Φ (n - Finsupp.single k 1)
  map_add' _ _ := funext fun _ => smul_add _ _ _
  map_smul' _ _ := funext fun _ => smul_comm _ _ _

/-- One quantum less in the wave `k`. -/
noncomputable def down (k : κ) : ((κ →₀ ℕ) → W) →ₗ[ℂ] ((κ →₀ ℕ) → W) where
  toFun Φ n := (√(n k + 1 : ℕ) : ℂ) • Φ (n + Finsupp.single k 1)
  map_add' _ _ := funext fun _ => smul_add _ _ _
  map_smul' _ _ := funext fun _ => smul_comm _ _ _

/-- The operator `B` of the matter, for every pattern. -/
noncomputable def on (B : W →L[ℂ] W) : ((κ →₀ ℕ) → W) →ₗ[ℂ] ((κ →₀ ℕ) → W) where
  toFun Φ n := B (Φ n)
  map_add' _ _ := funext fun _ => map_add B _ _
  map_smul' _ _ := funext fun _ => map_smul B _ _

theorem up_at (k : κ) (Φ : (κ →₀ ℕ) → W) (n : κ →₀ ℕ) : up k Φ n = (√(n k) : ℂ) • Φ (n - Finsupp.single k 1) := rfl
theorem down_at (k : κ) (Φ : (κ →₀ ℕ) → W) (n : κ →₀ ℕ) : down k Φ n = (√(n k + 1 : ℕ) : ℂ) • Φ (n + Finsupp.single k 1) := rfl
theorem on_at (B : W →L[ℂ] W) (Φ : (κ →₀ ℕ) → W) (n : κ →₀ ℕ) : on B Φ n = B (Φ n) := rfl

theorem down_on (B : W →L[ℂ] W) (k : κ) (Φ : (κ →₀ ℕ) → W) : down k (on B Φ) = on B (down k Φ) := funext fun _ => (map_smul B _ _).symm

theorem up_on (B : W →L[ℂ] W) (k : κ) (Φ : (κ →₀ ℕ) → W) : up k (on B Φ) = on B (up k Φ) := funext fun _ => (map_smul B _ _).symm

/-- The order in which two quanta are taken out does not matter. -/
theorem down_down (k l : κ) (Φ : (κ →₀ ℕ) → W) : down k (down l Φ) = down l (down k Φ) := by
  classical
  by_cases h : k = l
  · rw [h]
  · funext n
    simp only [down_at, Finsupp.add_apply, Finsupp.single_eq_of_ne (Ne.symm h), Finsupp.single_eq_of_ne h, add_zero]
    rw [smul_comm, add_right_comm]

/-- **To put a quantum in and take one out** in the two orders gives the same, if the waves are different. For the same wave the difference is the state itself. -/
theorem down_up [DecidableEq κ] (k l : κ) (Φ : (κ →₀ ℕ) → W) : down k (up l Φ) = up l (down k Φ) + if k = l then Φ else 0 := by
  funext n
  by_cases h : k = l
  · subst h
    rw [if_pos rfl, Pi.add_apply, down_at, up_at, up_at, down_at, raised, add_tsub_cancel_right, smul_smul, smul_smul]
    by_cases h0 : n k = 0
    · rw [h0]
      simp
    · have e : n - Finsupp.single k 1 + Finsupp.single k 1 = n := Powers.take_one h0
      have e1 : (n - Finsupp.single k 1 : κ →₀ ℕ) k + 1 = n k := by
        rw [Finsupp.tsub_apply, Finsupp.single_eq_same]
        omega
      rw [e, e1, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Real.mul_self_sqrt (Nat.cast_nonneg _)]
      push_cast
      rw [add_smul, one_smul]
  · rw [if_neg h, add_zero, down_at, up_at, up_at, down_at, Finsupp.add_apply, Finsupp.single_eq_of_ne (Ne.symm h), add_zero, Finsupp.tsub_apply, Finsupp.single_eq_of_ne h, tsub_zero, smul_comm]
    by_cases h0 : n l = 0
    · rw [h0]
      simp
    · congr 3
      ext i
      simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply]
      split_ifs with a b <;> try omega
      subst a b
      exact absurd rfl h

/-- The overlap of two states. -/
noncomputable def pair (u v : (κ →₀ ℕ) → W) : ℂ := ∑' n, ⟪u n, v n⟫_ℂ

theorem pair_conj (u v : (κ →₀ ℕ) → W) : conj (pair u v) = pair v u := by
  rw [pair, Complex.conj_tsum]
  exact tsum_congr fun n => inner_conj_symm _ _

/-- **A quantum more on one side is a quantum less on the other side.** This holds for all states. -/
theorem pair_move (k : κ) (u v : (κ →₀ ℕ) → W) : pair (up k u) v = pair u (down k v) := by
  rw [pair, pair, ← (raise_one k).tsum_eq fun n hn => ?_]
  · refine tsum_congr fun n => ?_
    simp only [up_at, down_at]
    rw [raised, add_tsub_cancel_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  · by_contra h
    refine hn ?_
    simp only [up_at]
    rw [not_raised h]
    simp

theorem pair_move' (k : κ) (u v : (κ →₀ ℕ) → W) : pair u (up k v) = pair (down k u) v := by rw [← pair_conj, pair_move, pair_conj]

theorem pair_on [CompleteSpace W] (B : W →L[ℂ] W) (u v : (κ →₀ ℕ) → W) : pair (on (adjoint B) u) v = pair u (on B v) := tsum_congr fun _ => adjoint_inner_left _ _ _

theorem pair_smul (c : ℂ) (u v : (κ →₀ ℕ) → W) : pair u (c • v) = c * pair u v := by
  rw [pair, pair, ← tsum_mul_left]
  exact tsum_congr fun n => inner_smul_right _ _ _

theorem pair_smul' (c : ℂ) (u v : (κ →₀ ℕ) → W) : pair (c • u) v = conj c * pair u v := by
  rw [← pair_conj, pair_smul, map_mul, pair_conj]

variable [Fintype κ]

/-- The mean of the power `p` of the number of quanta is finite. -/
def Upto (p : ℕ) (Φ : (κ →₀ ℕ) → W) : Prop := Summable fun n => ((total n + 1 : ℕ) : ℝ) ^ p * ‖Φ n‖ ^ 2

/-- **A state in which every power of the number of quanta has a finite mean.** -/
def Tame (Φ : (κ →₀ ℕ) → W) : Prop := ∀ p : ℕ, Upto p Φ

variable {u v : (κ →₀ ℕ) → W}

omit [InnerProductSpace ℂ W] in
theorem Tame.sq (h : Tame u) : Summable fun n => ‖u n‖ ^ 2 := (show Upto 0 u from h 0).congr fun n => by rw [pow_zero, one_mul]

omit [InnerProductSpace ℂ W] in
theorem Upto.add {p : ℕ} (h : Upto p u) (h' : Upto p v) : Upto p (u + v) := ((Summable.add h h').mul_left 2).of_nonneg_of_le (fun _ => by positivity) fun n => by
  have a : ‖(u + v) n‖ ^ 2 ≤ 2 * (‖u n‖ ^ 2 + ‖v n‖ ^ 2) := by
    have := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (u n) (v n)) 2
    rw [Pi.add_apply]
    nlinarith [sq_nonneg (‖u n‖ - ‖v n‖)]
  refine (mul_le_mul_of_nonneg_left a (by positivity)).trans_eq ?_
  ring

omit [InnerProductSpace ℂ W] in
theorem Tame.add (h : Tame u) (h' : Tame v) : Tame (u + v) := fun p => (h p).add (h' p)

omit [InnerProductSpace ℂ W] in
theorem tame_zero : Tame (0 : (κ →₀ ℕ) → W) := fun p => (summable_zero : Summable fun _ : κ →₀ ℕ => (0 : ℝ)).congr fun n => by simp

omit [InnerProductSpace ℂ W] in
theorem tame_sum {I : Type*} (s : Finset I) {F : I → (κ →₀ ℕ) → W} (h : ∀ i ∈ s, Tame (F i)) : Tame (∑ i ∈ s, F i) := Finset.sum_induction _ Tame (fun _ _ => Tame.add) tame_zero h

theorem Upto.on {p : ℕ} (h : Upto p u) (B : W →L[ℂ] W) : Upto p (on B u) := (Summable.mul_left (‖B‖ ^ 2) h).of_nonneg_of_le (fun _ => by positivity) fun n => by
  have a := pow_le_pow_left₀ (norm_nonneg _) (B.le_opNorm (u n)) 2
  refine (mul_le_mul_of_nonneg_left a (by positivity)).trans_eq ?_
  ring

theorem Tame.on (h : Tame u) (B : W →L[ℂ] W) : Tame (on B u) := fun p => (h p).on B

theorem Tame.smul (h : Tame u) (c : ℂ) : Tame (c • u) := fun p => (Summable.mul_left (‖c‖ ^ 2) (h p)).congr fun n => by
  rw [Pi.smul_apply, norm_smul]
  ring

theorem total_more (n : κ →₀ ℕ) (k : κ) : total (n + Finsupp.single k 1) = total n + 1 := by
  classical
  simp [total, Finset.sum_add_distrib, Finsupp.single_apply]

theorem root_sq (m : ℕ) (w : W) : ‖(√(m : ℝ) : ℂ) • w‖ ^ 2 = m * ‖w‖ ^ 2 := by
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]

theorem Upto.up {p : ℕ} (h : Upto (p + 1) u) (k : κ) : Upto p (up k u) := by
  refine ((raise_one k).summable_iff fun n hn => ?_).mp ?_
  · rw [up_at, not_raised hn]
    simp
  · refine (Summable.mul_left (2 ^ p) h).of_nonneg_of_le (fun _ => by simp only [Function.comp_apply]; positivity) fun n => ?_
    simp only [Function.comp_apply, up_at]
    rw [root_sq, raised, add_tsub_cancel_right, total_more]
    have a : ((total n + 1 + 1 : ℕ) : ℝ) ≤ 2 * (total n + 1 : ℕ) := by push_cast; linarith [(Nat.cast_nonneg (total n) : (0 : ℝ) ≤ total n)]
    have b : ((n k + 1 : ℕ) : ℝ) ≤ (total n + 1 : ℕ) := by exact_mod_cast Nat.succ_le_succ (Asklight.le_total n k)
    calc _ ≤ (2 * ((total n + 1 : ℕ) : ℝ)) ^ p * (((total n + 1 : ℕ) : ℝ) * ‖u n‖ ^ 2) := by gcongr
      _ = _ := by rw [mul_pow, pow_succ]; ring

theorem Tame.up (h : Tame u) (k : κ) : Tame (up k u) := fun p => (h (p + 1)).up k

theorem Upto.down {p : ℕ} (h : Upto (p + 1) u) (k : κ) : Upto p (down k u) := by
  refine (Summable.comp_injective h (raise_one k)).of_nonneg_of_le (fun _ => by positivity) fun n => ?_
  simp only [Function.comp_apply, down_at]
  rw [root_sq, total_more]
  have a : ((total n + 1 : ℕ) : ℝ) ≤ (total n + 1 + 1 : ℕ) := by exact_mod_cast Nat.le_succ _
  have b : ((n k + 1 : ℕ) : ℝ) ≤ (total n + 1 + 1 : ℕ) := by exact_mod_cast (Nat.succ_le_succ (Asklight.le_total n k)).trans (Nat.le_succ _)
  calc _ ≤ ((total n + 1 + 1 : ℕ) : ℝ) ^ p * (((total n + 1 + 1 : ℕ) : ℝ) * ‖u (n + Finsupp.single k 1)‖ ^ 2) := by gcongr
    _ = _ := by rw [pow_succ]; ring

theorem Tame.down (h : Tame u) (k : κ) : Tame (down k u) := fun p => (h (p + 1)).down k

omit [Fintype κ] in
theorem pair_adds (hu : Summable fun n => ‖u n‖ ^ 2) (hv : Summable fun n => ‖v n‖ ^ 2) : Summable fun n => ⟪u n, v n⟫_ℂ :=
  (hu.add hv).of_norm_bounded fun n => (norm_inner_le_norm _ _).trans (by nlinarith [sq_nonneg (‖u n‖ - ‖v n‖), sq_nonneg ‖u n‖, sq_nonneg ‖v n‖])

theorem pair_add {w : (κ →₀ ℕ) → W} (hw : Tame w) (hu : Tame u) (hv : Tame v) : pair w (u + v) = pair w u + pair w v := by
  rw [pair, pair, pair, ← (pair_adds hw.sq hu.sq).tsum_add (pair_adds hw.sq hv.sq)]
  exact tsum_congr fun n => inner_add_right _ _ _

theorem pair_add' {w : (κ →₀ ℕ) → W} (hw : Tame w) (hu : Tame u) (hv : Tame v) : pair (u + v) w = pair u w + pair v w := by
  rw [← pair_conj, pair_add hw hu hv, map_add, pair_conj, pair_conj]

omit [Fintype κ] in
theorem pair_zero (w : (κ →₀ ℕ) → W) : pair w 0 = 0 := by simp [pair]

theorem pair_sum {I : Type*} (s : Finset I) {w : (κ →₀ ℕ) → W} (hw : Tame w) {F : I → (κ →₀ ℕ) → W} (h : ∀ i, Tame (F i)) : pair w (∑ i ∈ s, F i) = ∑ i ∈ s, pair w (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, pair_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, pair_add hw (h a) (tame_sum s fun i _ => h i), ih]

theorem pair_sum' {I : Type*} (s : Finset I) {w : (κ →₀ ℕ) → W} (hw : Tame w) {F : I → (κ →₀ ℕ) → W} (h : ∀ i, Tame (F i)) : pair (∑ i ∈ s, F i) w = ∑ i ∈ s, pair (F i) w := by
  rw [← pair_conj, pair_sum s hw h, map_sum]
  exact Finset.sum_congr rfl fun i _ => pair_conj _ _

/-- The length of a state. -/
noncomputable def len (u : (κ →₀ ℕ) → W) : ℝ := √(∑' n, ‖u n‖ ^ 2)

omit [Fintype κ] [InnerProductSpace ℂ W] in
theorem len_nonneg (u : (κ →₀ ℕ) → W) : 0 ≤ len u := Real.sqrt_nonneg _

omit [Fintype κ] [InnerProductSpace ℂ W] in
theorem len_sq (u : (κ →₀ ℕ) → W) : len u ^ 2 = ∑' n, ‖u n‖ ^ 2 := Real.sq_sqrt (tsum_nonneg fun _ => sq_nonneg _)

omit [Fintype κ] in
theorem pair_self (u : (κ →₀ ℕ) → W) : pair u u = ((len u ^ 2 : ℝ) : ℂ) := by
  rw [len_sq, pair, Complex.ofReal_tsum]
  refine tsum_congr fun n => ?_
  rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
  rfl

theorem pair_le (hu : Tame u) (hv : Tame v) : ‖pair u v‖ ≤ len u * len v := by
  have s : Summable fun n => ‖u n‖ * ‖v n‖ := (hu.sq.add hv.sq).of_nonneg_of_le (fun _ => by positivity) fun n => by nlinarith [sq_nonneg (‖u n‖ - ‖v n‖), sq_nonneg ‖u n‖, sq_nonneg ‖v n‖]
  refine (norm_tsum_le_tsum_norm (pair_adds hu.sq hv.sq).norm).trans ((Summable.tsum_le_tsum (fun n => norm_inner_le_norm _ _) (pair_adds hu.sq hv.sq).norm s).trans ?_)
  refine s.tsum_le_of_sum_le fun t => ?_
  rw [len, len, ← Real.sqrt_mul (tsum_nonneg fun _ => sq_nonneg _)]
  refine Real.le_sqrt_of_sq_le ((Finset.sum_mul_sq_le_sq_mul_sq t _ _).trans ?_)
  exact mul_le_mul (hu.sq.sum_le_tsum t fun _ _ => sq_nonneg _) (hv.sq.sum_le_tsum t fun _ _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _) (tsum_nonneg fun _ => sq_nonneg _)

theorem len_on (hu : Tame u) (B : W →L[ℂ] W) : len (on B u) ≤ ‖B‖ * len u := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (norm_nonneg _) (len_nonneg _))
  rw [mul_pow, len_sq, len_sq, ← tsum_mul_left]
  refine (hu.on B).sq.tsum_le_tsum (fun n => ?_) (hu.sq.mul_left _)
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (B.le_opNorm _) 2

omit [Fintype κ] in
/-- With one quantum taken out of the wave `k`, the square of the length is the mean number of quanta in it. -/
theorem len_down (k : κ) (u : (κ →₀ ℕ) → W) : len (down k u) ^ 2 = ∑' n, n k * ‖u n‖ ^ 2 := by
  rw [len_sq, ← (raise_one k).tsum_eq (f := fun n : κ →₀ ℕ => (n k : ℝ) * ‖u n‖ ^ 2) fun n hn => ?_]
  · refine tsum_congr fun n => ?_
    rw [down_at, root_sq, raised]
  · by_contra h
    refine hn ?_
    simp only
    rw [not_raised h]
    simp

/-- With one quantum put into the wave `k` it is one more. -/
theorem len_up [DecidableEq κ] (k : κ) (hu : Tame u) : len (up k u) ^ 2 = len (down k u) ^ 2 + len u ^ 2 := by
  have h : pair (up k u) (up k u) = pair (down k u) (down k u) + pair u u := by
    rw [pair_move, down_up, if_pos rfl, pair_add hu ((hu.down k).up k) hu, pair_move']
  rw [pair_self, pair_self, pair_self] at h
  exact_mod_cast h

/-- The interaction in these words. -/
theorem acts_parts [DecidableEq κ] [CompleteSpace W] (A : κ → W →L[ℂ] W) (Φ : (κ →₀ ℕ) → W) : acts A Φ = ∑ k, (up k (on (A k) Φ) + down k (on (adjoint (A k)) Φ)) := funext fun n => by
  rw [acts, Finset.sum_apply]
  rfl

theorem acts_upto [DecidableEq κ] [CompleteSpace W] (A : κ → W →L[ℂ] W) {Φ : (κ →₀ ℕ) → W} {p : ℕ} (h : Upto (p + 1) Φ) : Upto p (acts A Φ) := by
  rw [acts_parts]
  exact Finset.sum_induction _ (Upto p) (fun _ _ => Upto.add) (tame_zero p) fun k _ => ((h.on _).up k).add ((h.on _).down k)

theorem acts_tame [DecidableEq κ] [CompleteSpace W] (A : κ → W →L[ℂ] W) {Φ : (κ →₀ ℕ) → W} (h : Tame Φ) : Tame (acts A Φ) := fun p => acts_upto A (h (p + 1))

theorem len_add (hu : Tame u) (hv : Tame v) : len (u + v) ≤ len u + len v := by
  refine le_of_sq_le_sq ?_ (add_nonneg (len_nonneg _) (len_nonneg _))
  have h := congrArg Complex.re (pair_self (u + v))
  rw [pair_add (hu.add hv) hu hv, pair_add' hu hu hv, pair_add' hv hu hv, pair_self, pair_self, Complex.ofReal_re] at h
  simp only [Complex.add_re, Complex.ofReal_re] at h
  have a := (Complex.re_le_norm (pair u v)).trans (pair_le hu hv)
  have b := (Complex.re_le_norm (pair v u)).trans (pair_le hv hu)
  nlinarith

omit [Fintype κ] [InnerProductSpace ℂ W] in
theorem len_zero : len (0 : (κ →₀ ℕ) → W) = 0 := by simp [len]

theorem len_sum {I : Type*} (s : Finset I) {F : I → (κ →₀ ℕ) → W} (h : ∀ i, Tame (F i)) : len (∑ i ∈ s, F i) ≤ ∑ i ∈ s, len (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, len_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (len_add (h a) (tame_sum s fun i _ => h i)).trans (by linarith)

omit [Fintype κ] in
theorem len_smul (c : ℂ) (u : (κ →₀ ℕ) → W) : len (c • u) = ‖c‖ * len u := by
  rw [len, len, ← Real.sqrt_sq (norm_nonneg c), ← Real.sqrt_mul (sq_nonneg _), ← tsum_mul_left]
  congr 1
  exact tsum_congr fun n => by rw [Pi.smul_apply, norm_smul, mul_pow]

/-- The mean of the power `p` of the number of all quanta and one more. -/
noncomputable def much (p : ℕ) (u : (κ →₀ ℕ) → W) : ℝ := ∑' n, ((total n + 1 : ℕ) : ℝ) ^ p * ‖u n‖ ^ 2

omit [InnerProductSpace ℂ W] in
theorem much_nonneg (p : ℕ) (u : (κ →₀ ℕ) → W) : 0 ≤ much p u := tsum_nonneg fun _ => by positivity

omit [InnerProductSpace ℂ W] in
theorem much_zero (u : (κ →₀ ℕ) → W) : much 0 u = len u ^ 2 := by
  rw [len_sq, much]
  exact tsum_congr fun n => by rw [pow_zero, one_mul]

/-- One quantum more in one wave. -/
theorem much_up {p : ℕ} (h : Upto (p + 1) u) (k : κ) : much p (up k u) ≤ 2 ^ p * much (p + 1) u := by
  rw [much, much, ← tsum_mul_left, ← (raise_one k).tsum_eq fun n hn => ?_]
  · refine ((h.up k).comp_injective (raise_one k)).tsum_le_tsum (fun n => ?_) (Summable.mul_left (2 ^ p) h)
    rw [up_at, root_sq, raised, add_tsub_cancel_right, total_more]
    have a : ((total n + 1 + 1 : ℕ) : ℝ) ≤ 2 * (total n + 1 : ℕ) := by push_cast; linarith [(Nat.cast_nonneg (total n) : (0 : ℝ) ≤ total n)]
    have b : ((n k + 1 : ℕ) : ℝ) ≤ (total n + 1 : ℕ) := by exact_mod_cast Nat.succ_le_succ (Asklight.le_total n k)
    calc _ ≤ (2 * ((total n + 1 : ℕ) : ℝ)) ^ p * (((total n + 1 : ℕ) : ℝ) * ‖u n‖ ^ 2) := by gcongr
      _ = _ := by rw [mul_pow, pow_succ]; ring
  · by_contra h'
    refine hn ?_
    simp only [up_at]
    rw [not_raised h']
    simp

#print axioms up_at
#print axioms down_at
#print axioms on_at
#print axioms down_on
#print axioms up_on
#print axioms down_down
#print axioms down_up
#print axioms pair_conj
#print axioms pair_move
#print axioms pair_move'
#print axioms pair_on
#print axioms pair_smul
#print axioms pair_smul'
#print axioms Tame.sq
#print axioms Upto.add
#print axioms Tame.add
#print axioms tame_zero
#print axioms tame_sum
#print axioms Upto.on
#print axioms Tame.on
#print axioms Tame.smul
#print axioms total_more
#print axioms root_sq
#print axioms Upto.up
#print axioms Tame.up
#print axioms Upto.down
#print axioms Tame.down
#print axioms pair_adds
#print axioms pair_add
#print axioms pair_add'
#print axioms pair_zero
#print axioms pair_sum
#print axioms pair_sum'
#print axioms len_nonneg
#print axioms len_sq
#print axioms pair_self
#print axioms pair_le
#print axioms len_on
#print axioms len_down
#print axioms len_up
#print axioms acts_parts
#print axioms acts_upto
#print axioms acts_tame
#print axioms len_add
#print axioms len_zero
#print axioms len_sum
#print axioms len_smul
#print axioms much_nonneg
#print axioms much_zero
#print axioms much_up
end Pairsums
