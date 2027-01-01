import Askall
import Geomcount

/- **What the matter does if all waves are asked for amplitude and phase.** `Φ n` is the part of a state in which the waves have the pattern `n` of quanta. If one finds the light in the coherent state with the amplitudes `z`, the matter is in the state `seen Φ z`. The interaction puts a quantum into a wave `k` and acts on the matter with `A k`, or takes one out and acts with the adjoint of `A k`, with the true strength of light (`acts`). **For the state that is found, this is the force of the classical wave with the amplitudes `z`, and a rest** (`acts_seen`). The rest is exact, and its mean square is the sum of the squares of the vectors `adjoint (A k) (Φ n)` (`rest_norm`). So it is at most the sum of the squares of the strengths of single quanta (`rest_le`), however many waves and quanta there are. -/
namespace Asklight
open MeasureTheory Filter Topology Fading Portrait Powers Rowsum Askall ContinuousLinearMap
open scoped ComplexConjugate Nat InnerProductSpace

variable {κ : Type*} [Fintype κ] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- The number of all quanta. -/
def total (n : κ →₀ ℕ) : ℕ := ∑ k, n k

theorem le_total (n : κ →₀ ℕ) (k : κ) : n k ≤ total n := Finset.single_le_sum (f := fun k => n k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)

theorem amp_size (n : κ →₀ ℕ) (z : κ → ℂ) : ‖amp n z‖ ^ 2 = Real.exp (-square z) * ∏ k, (‖z k‖ ^ 2) ^ n k / (n k)! := by
  have p : (0 : ℝ) < many n := by exact_mod_cast many_pos n
  have e : Real.exp (-square z / 2) ^ 2 = Real.exp (-square z) := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [amp, norm_mul, norm_mul, mul_pow, mul_pow, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), e, Real.norm_of_nonneg (by positivity), inv_pow, Real.sq_sqrt p.le, Finset.prod_div_distrib, mon]
  have q : ‖(∏ k, z k ^ (0 : κ →₀ ℕ) k) * ∏ k, conj (z k) ^ n k‖ ^ 2 = ∏ k, (‖z k‖ ^ 2) ^ n k := by
    simp only [Finsupp.coe_zero, Pi.zero_apply, pow_zero, Finset.prod_const_one, one_mul, norm_prod, norm_pow, RCLike.norm_conj]
    rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl fun k _ => by rw [← pow_mul, ← pow_mul, mul_comm]
  rw [q, many]
  push_cast
  ring

/-- All chances together are at most one. -/
theorem amp_most (z : κ → ℂ) (t : Finset (κ →₀ ℕ)) : ∑ n ∈ t, ‖amp n z‖ ^ 2 ≤ 1 := by
  classical
  have sub : t ⊆ Geomcount.range (fun _ => 0) fun k => ∑ n ∈ t, n k := fun n hn => Geomcount.range_mem.mpr fun k => ⟨Nat.zero_le _, Finset.single_le_sum (f := fun n : κ →₀ ℕ => n k) (fun _ _ => Nat.zero_le _) hn⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => sq_nonneg _).trans ?_
  simp only [amp_size]
  rw [← Finset.mul_sum, Geomcount.range, Finset.sum_map]
  have e : ∀ x : κ → ℕ, ∏ k, (‖z k‖ ^ 2) ^ (Finsupp.equivFunOnFinite.symm x : κ →₀ ℕ) k / ((Finsupp.equivFunOnFinite.symm x : κ →₀ ℕ) k)! = ∏ k, (‖z k‖ ^ 2) ^ x k / (x k)! := fun _ => rfl
  have big : ∑ x ∈ Fintype.piFinset fun k => Finset.Icc 0 (∑ n ∈ t, n k), ∏ k, (‖z k‖ ^ 2) ^ x k / (x k)! ≤ Real.exp (square z) := by
    rw [← Finset.prod_univ_sum (t := fun k => Finset.Icc 0 (∑ n ∈ t, n k)) (f := fun k j => (‖z k‖ ^ 2) ^ j / j !), square, Real.exp_sum]
    refine Finset.prod_le_prod (fun k _ => Finset.sum_nonneg fun j _ => by positivity) fun k _ => ?_
    rw [show Finset.Icc 0 (∑ n ∈ t, n k) = Finset.range (∑ n ∈ t, n k + 1) by ext j; simp [Nat.lt_succ_iff]]
    exact Real.sum_le_exp_of_nonneg (sq_nonneg _) _
  have k := mul_le_mul_of_nonneg_left big (Real.exp_nonneg (-square z))
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at k
  exact k

theorem amp_adds (z : κ → ℂ) : Summable fun n : κ →₀ ℕ => ‖amp n z‖ ^ 2 := summable_of_sum_le (fun _ => sq_nonneg _) (amp_most z)

/-- The chances fall off faster than any power of the number of quanta grows. -/
theorem amp_grown (z : κ → ℂ) : Summable fun n : κ →₀ ℕ => (2 ^ total n * ‖amp n z‖) ^ 2 := by
  refine ((amp_adds fun k => 2 * z k).mul_left (Real.exp (3 * square z))).congr fun n => ?_
  rw [mul_pow, amp_size, amp_size]
  have s : square (fun k => 2 * z k) = 4 * square z := by
    rw [square, square, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [norm_mul, mul_pow, Complex.norm_two]; norm_num
  have q : ∏ k, (‖2 * z k‖ ^ 2) ^ n k / (n k)! = (2 ^ total n) ^ 2 * ∏ k, (‖z k‖ ^ 2) ^ n k / (n k)! := by
    rw [total, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [norm_mul, Complex.norm_two, mul_pow, mul_pow, mul_div_assoc]
    congr 1
    rw [← pow_mul, ← pow_mul, mul_comm]
  rw [s, q, ← mul_assoc, ← Real.exp_add, show 3 * square z + -(4 * square z) = -square z by ring]
  ring

omit [InnerProductSpace ℂ W] in
/-- A sum over all patterns converges if both factors have finite sums of squares. -/
theorem adds_up [NormedSpace ℂ W] [CompleteSpace W] {I : Type*} {c : I → ℂ} {v : I → W} (hc : Summable fun i => ‖c i‖ ^ 2) (hv : Summable fun i => ‖v i‖ ^ 2) : Summable fun i => c i • v i :=
  (hc.add hv).of_norm_bounded fun i => by
    rw [norm_smul]
    nlinarith [sq_nonneg (‖c i‖ - ‖v i‖), sq_nonneg ‖c i‖, sq_nonneg ‖v i‖]

/-- The state of the matter if the light is found with the amplitudes `z`. -/
noncomputable def seen (Φ : (κ →₀ ℕ) → W) (z : κ → ℂ) : W := ∑' n, amp n z • Φ n

theorem seen_sum [CompleteSpace W] {Φ : (κ →₀ ℕ) → W} (hΦ : Summable fun n => ‖Φ n‖ ^ 2) (z : κ → ℂ) : HasSum (fun n => amp n z • Φ n) (seen Φ z) := (adds_up (amp_adds z) hΦ).hasSum

variable [DecidableEq κ]

omit [Fintype κ] [DecidableEq κ] in
theorem raise_one (k : κ) : Function.Injective fun n : κ →₀ ℕ => n + Finsupp.single k 1 := add_left_injective _

omit [Fintype κ] [DecidableEq κ] in
theorem not_raised {k : κ} {n : κ →₀ ℕ} (h : n ∉ Set.range fun n : κ →₀ ℕ => n + Finsupp.single k 1) : n k = 0 := by
  by_contra h0
  exact h ⟨n - Finsupp.single k 1, take_one h0⟩

omit [Fintype κ] [DecidableEq κ] in
theorem raised (n : κ →₀ ℕ) (k : κ) : (n + Finsupp.single k 1 : κ →₀ ℕ) k = n k + 1 := by rw [Finsupp.add_apply, Finsupp.single_eq_same]

/-- One more quantum in the wave `k` gives one more factor. -/
theorem amp_more (k : κ) (n : κ →₀ ℕ) (z : κ → ℂ) : (√(n k + 1 : ℕ) : ℂ) * amp (n + Finsupp.single k 1) z = conj (z k) * amp n z := by
  have e := root_many (n := n + Finsupp.single k 1) (k := k)
  rw [raised, add_tsub_cancel_right] at e
  have p : (0 : ℝ) < √((n k + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast Nat.succ_pos _)
  have e2 : √((n k + 1 : ℕ) : ℝ) * (√(many (n + Finsupp.single k 1)))⁻¹ = (√(many n))⁻¹ := by
    have sq : √((n k + 1 : ℕ) : ℝ) * √((n k + 1 : ℕ) : ℝ) = (n k + 1 : ℕ) := Real.mul_self_sqrt (by positivity)
    apply mul_left_cancel₀ p.ne'
    rw [← mul_assoc, sq, e]
  have e3 : (√(n k + 1 : ℕ) : ℂ) * (((√(many (n + Finsupp.single k 1)))⁻¹ : ℝ) : ℂ) = (((√(many n))⁻¹ : ℝ) : ℂ) := by exact_mod_cast e2
  rw [amp, amp, mon_more']
  linear_combination (conj (z k) * mon 0 n z * (Real.exp (-square z / 2) : ℂ)) * e3

omit [DecidableEq κ] in
theorem down_more (k : κ) (n : κ →₀ ℕ) (z : κ → ℂ) : down k (n + Finsupp.single k 1) z = (√(n k + 1 : ℕ) : ℂ) * amp n z := by
  rw [down, raised, add_tsub_cancel_right]

omit [DecidableEq κ] in
theorem down_adds (k : κ) (z : κ → ℂ) : Summable fun n : κ →₀ ℕ => ‖down k n z‖ ^ 2 := by
  refine ((raise_one k).summable_iff fun n hn => ?_).mp ?_
  · rw [down, not_raised hn]
    simp
  · refine (amp_grown z).of_nonneg_of_le (fun _ => sq_nonneg _) fun n => ?_
    simp only [Function.comp_apply]
    rw [down_more, norm_mul, mul_pow, mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]
    have a : n k + 1 ≤ 2 ^ total n := (Nat.succ_le_succ (le_total n k)).trans (Nat.lt_two_pow_self)
    have b : ((n k + 1 : ℕ) : ℝ) ≤ 2 ^ total n := by exact_mod_cast a
    exact b.trans (le_self_pow₀ (one_le_pow₀ one_le_two) two_ne_zero)

omit [DecidableEq κ] in
theorem left_adds (k : κ) (z : κ → ℂ) : Summable fun n : κ →₀ ℕ => ‖left k n z‖ ^ 2 := by
  refine (((down_adds k z).add ((amp_adds z).mul_left (‖z k‖ ^ 2))).mul_left 2).of_nonneg_of_le (fun _ => sq_nonneg _) fun n => ?_
  have h := norm_sub_le (down k n z) (z k * amp n z)
  rw [norm_mul] at h
  have h0 := norm_nonneg (left k n z)
  rw [left] at *
  nlinarith [sq_nonneg (‖down k n z‖ - ‖z k‖ * ‖amp n z‖), sq_nonneg (‖down k n z‖ + ‖z k‖ * ‖amp n z‖)]

variable [CompleteSpace W]

/-- **The interaction of matter and light.** It puts one quantum into the wave `k` and acts on the matter with `A k`, or it takes one out and acts with the adjoint. The roots are those of true light. -/
noncomputable def acts (A : κ → W →L[ℂ] W) (Φ : (κ →₀ ℕ) → W) (n : κ →₀ ℕ) : W := ∑ k, ((√(n k) : ℂ) • A k (Φ (n - Finsupp.single k 1)) + (√(n k + 1 : ℕ) : ℂ) • adjoint (A k) (Φ (n + Finsupp.single k 1)))

/-- The force of the classical light with the amplitudes `z` on the matter. -/
noncomputable def push (A : κ → W →L[ℂ] W) (z : κ → ℂ) : W →L[ℂ] W := ∑ k, (conj (z k) • A k + z k • adjoint (A k))

/-- The rest: what the single quanta do beyond the classical force. -/
noncomputable def rest (A : κ → W →L[ℂ] W) (Φ : (κ →₀ ℕ) → W) (z : κ → ℂ) : W := ∑ k, ∑' n, left k n z • adjoint (A k) (Φ n)

omit [Fintype κ] [DecidableEq κ] [CompleteSpace W] in
theorem sent (B : W →L[ℂ] W) {Φ : (κ →₀ ℕ) → W} (hΦ : Summable fun n => ‖Φ n‖ ^ 2) : Summable fun n => ‖B (Φ n)‖ ^ 2 :=
  (hΦ.mul_left (‖B‖ ^ 2)).of_nonneg_of_le (fun _ => sq_nonneg _) fun n => by rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (B.le_opNorm _) 2

/-- **For the state that is found, the interaction is the force of the classical light, and the rest.** -/
theorem acts_seen (A : κ → W →L[ℂ] W) {Φ : (κ →₀ ℕ) → W} (hΦ : Summable fun n => ‖Φ n‖ ^ 2) (z : κ → ℂ) : HasSum (fun n => amp n z • acts A Φ n) (push A z (seen Φ z) + rest A Φ z) := by
  have into : ∀ k, HasSum (fun n => amp n z • (√(n k) : ℂ) • A k (Φ (n - Finsupp.single k 1))) (conj (z k) • A k (seen Φ z)) := fun k => by
    refine ((raise_one k).hasSum_iff fun n hn => ?_).mp ?_
    · rw [not_raised hn]
      simp
    · refine (((seen_sum hΦ z).mapL (A k)).const_smul (conj (z k))).congr_fun fun n => ?_
      simp only [Function.comp_apply]
      rw [raised, add_tsub_cancel_right, map_smul, smul_smul, smul_smul, ← amp_more, mul_comm]
  have out : ∀ k, HasSum (fun n => amp n z • (√(n k + 1 : ℕ) : ℂ) • adjoint (A k) (Φ (n + Finsupp.single k 1))) (z k • adjoint (A k) (seen Φ z) + ∑' n, left k n z • adjoint (A k) (Φ n)) := fun k => by
    have a := ((seen_sum hΦ z).mapL (adjoint (A k))).const_smul (z k)
    have b := (adds_up (left_adds k z) (sent (adjoint (A k)) hΦ)).hasSum
    have c := (raise_one k).hasSum_iff (f := fun n => down k n z • adjoint (A k) (Φ n)) (a := z k • adjoint (A k) (seen Φ z) + ∑' n, left k n z • adjoint (A k) (Φ n)) fun n hn => by
      show down k n z • _ = 0
      rw [down, not_raised hn]
      simp
    refine (c.mpr ((a.add b).congr_fun fun n => ?_)).congr_fun fun n => ?_
    · rw [map_smul, smul_smul, ← add_smul, left]
      congr 1
      ring
    · simp only [Function.comp_apply]
      rw [down_more, smul_smul, mul_comm]
  have h := hasSum_sum (s := Finset.univ) fun k _ => (into k).add (out k)
  have e1 : (fun n => ∑ k, (amp n z • (√(n k) : ℂ) • A k (Φ (n - Finsupp.single k 1)) + amp n z • (√(n k + 1 : ℕ) : ℂ) • adjoint (A k) (Φ (n + Finsupp.single k 1)))) = fun n => amp n z • acts A Φ n := funext fun n => by
    rw [acts, Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ => (smul_add _ _ _).symm
  have e2 : ∑ k, (conj (z k) • A k (seen Φ z) + (z k • adjoint (A k) (seen Φ z) + ∑' n, left k n z • adjoint (A k) (Φ n))) = push A z (seen Φ z) + rest A Φ z := by
    rw [push, rest, ContinuousLinearMap.sum_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by
      rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, add_assoc]
  rwa [e1, e2] at h

omit [DecidableEq κ] in
/-- A sum of squares over finitely many waves and all patterns. -/
theorem both {g : κ × (κ →₀ ℕ) → ℝ} (g0 : ∀ i, 0 ≤ g i) (h : ∀ k, Summable fun n => g (k, n)) : Summable g := (summable_prod_of_nonneg g0).mpr ⟨h, (hasSum_fintype _).summable⟩

omit [DecidableEq κ] in
/-- All terms of the rest, for all waves and all patterns together. -/
theorem rest_sum (A : κ → W →L[ℂ] W) {Φ : (κ →₀ ℕ) → W} (hΦ : Summable fun n => ‖Φ n‖ ^ 2) (z : κ → ℂ) : HasSum (fun i : κ × (κ →₀ ℕ) => left i.1 i.2 z • adjoint (A i.1) (Φ i.2)) (rest A Φ z) := by
  have s1 : Summable fun i : κ × (κ →₀ ℕ) => ‖left i.1 i.2 z‖ ^ 2 := both (fun _ => sq_nonneg _) fun k => left_adds k z
  have s2 : Summable fun i : κ × (κ →₀ ℕ) => ‖adjoint (A i.1) (Φ i.2)‖ ^ 2 := both (fun _ => sq_nonneg _) fun k => sent (adjoint (A k)) hΦ
  have a := adds_up s1 s2
  have e := a.tsum_prod' fun k => adds_up (left_adds k z) (sent (adjoint (A k)) hΦ)
  have e2 : ∑' i : κ × (κ →₀ ℕ), left i.1 i.2 z • adjoint (A i.1) (Φ i.2) = rest A Φ z := e.trans (tsum_fintype _)
  rw [← e2]
  exact a.hasSum

/-- **The mean square of the rest** is the sum of the squares of what the single quanta do. -/
theorem rest_norm (A : κ → W →L[ℂ] W) {Φ : (κ →₀ ℕ) → W} (hΦ : Summable fun n => ‖Φ n‖ ^ 2) : MemLp (rest A Φ) 2 (area κ) ∧ ∫ z, ‖rest A Φ z‖ ^ 2 ∂(area κ) = ∑ k, ∑' n, ‖adjoint (A k) (Φ n)‖ ^ 2 := by
  have s2 : Summable fun i : κ × (κ →₀ ℕ) => ‖adjoint (A i.1) (Φ i.2)‖ ^ 2 := both (fun _ => sq_nonneg _) fun k => sent (adjoint (A k)) hΦ
  have h := Eventually.of_forall (f := ae (area κ)) (rest_sum A hΦ)
  refine ⟨left_apart.inside s2 h, (row_norm left_apart s2 h).trans ?_⟩
  rw [s2.tsum_prod' fun k => sent (adjoint (A k)) hΦ, tsum_fintype]

/-- **The rest is small if single quanta act weakly**, however many waves and quanta there are. -/
theorem rest_le (A : κ → W →L[ℂ] W) {Φ : (κ →₀ ℕ) → W} (hΦ : Summable fun n => ‖Φ n‖ ^ 2) : ∫ z, ‖rest A Φ z‖ ^ 2 ∂(area κ) ≤ (∑ k, ‖A k‖ ^ 2) * ∑' n, ‖Φ n‖ ^ 2 := by
  rw [(rest_norm A hΦ).2, Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [← tsum_mul_left]
  refine (sent (adjoint (A k)) hΦ).tsum_le_tsum (fun n => ?_) (hΦ.mul_left _)
  rw [← mul_pow, ← LinearIsometryEquiv.norm_map (adjoint (𝕜 := ℂ) (E := W) (F := W)) (A k)]
  exact pow_le_pow_left₀ (norm_nonneg _) ((adjoint (A k)).le_opNorm _) 2

/-- **What is found shows the state exactly.** The mean of every quantity `B` of the matter over all amplitudes of the light is its mean in the state. -/
theorem seen_shows {Φ : (κ →₀ ℕ) → W} (hΦ : Summable fun n => ‖Φ n‖ ^ 2) (B : W →L[ℂ] W) : HasSum (fun n => ⟪Φ n, B (Φ n)⟫_ℂ) (∫ z, ⟪seen Φ z, B (seen Φ z)⟫_ℂ ∂(area κ)) :=
  row_overlap amp_apart hΦ (sent B hΦ) (Eventually.of_forall (seen_sum hΦ)) (Eventually.of_forall fun z => by simpa only [map_smul] using (seen_sum hΦ z).mapL B)

theorem seen_norm {Φ : (κ →₀ ℕ) → W} (hΦ : Summable fun n => ‖Φ n‖ ^ 2) : MemLp (seen Φ) 2 (area κ) ∧ ∫ z, ‖seen Φ z‖ ^ 2 ∂(area κ) = ∑' n, ‖Φ n‖ ^ 2 :=
  ⟨amp_apart.inside hΦ (Eventually.of_forall (seen_sum hΦ)), row_norm amp_apart hΦ (Eventually.of_forall (seen_sum hΦ))⟩

#print axioms le_total
#print axioms amp_size
#print axioms amp_most
#print axioms amp_adds
#print axioms amp_grown
#print axioms adds_up
#print axioms seen_sum
#print axioms raise_one
#print axioms not_raised
#print axioms raised
#print axioms amp_more
#print axioms down_more
#print axioms down_adds
#print axioms left_adds
#print axioms sent
#print axioms acts_seen
#print axioms both
#print axioms rest_sum
#print axioms rest_norm
#print axioms rest_le
#print axioms seen_shows
#print axioms seen_norm
end Asklight
