import Opentime

/- **States in which infinitely many waves act on matter.** A state of the matter and one wave with one exact energy is given. All other waves act on the matter with strengths that are the same for all states of the matter. Then there is a state of the whole with one exact energy (`dressed`). In it each of the other waves is in the state of a classical wave, moved away from its empty state. The other waves act with their true strength, which has no bound. They only add a number to the energy of the matter, so this is a simple example. The mean number of all quanta is finite (`coat_quanta`). -/
namespace Opencoat
open scoped InnerProductSpace Topology
open Filter hiding join
open ContinuousLinearMap MeasureTheory Anyrest Openfield Openclock Waveclocks
open OneTime (turn turn_norm turn_add)

variable {κ : Type*}

/-- The amplitude of the pattern `m` if every wave is a classical wave with the amplitude `α k`, up to a common factor. -/
noncomputable def amp (α : κ → ℝ) (m : κ →₀ ℕ) : ℝ := m.prod fun k j => α k ^ j / √(j.factorial)

theorem amp_zero (α : κ → ℝ) : amp α 0 = 1 := Finsupp.prod_zero_index

/-- One more quantum gives one more factor. -/
theorem amp_up (α : κ → ℝ) (m : κ →₀ ℕ) (k : κ) : √(m k + 1 : ℕ) * amp α (m + Finsupp.single k 1) = α k * amp α m := by
  classical
  set s := insert k m.support with hs
  have h1 : amp α m = ∏ i ∈ s, α i ^ m i / √((m i).factorial) := Finsupp.prod_of_support_subset m (Finset.subset_insert _ _) _ fun i _ => by simp
  have h2 : amp α (m + Finsupp.single k 1) = ∏ i ∈ s, α i ^ (m + Finsupp.single k 1 : κ →₀ ℕ) i / √(((m + Finsupp.single k 1 : κ →₀ ℕ) i).factorial) := by
    refine Finsupp.prod_of_support_subset _ (fun i hi => ?_) _ fun i _ => by simp
    rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply] at hi
    rw [hs, Finset.mem_insert, Finsupp.mem_support_iff]
    by_cases e : k = i
    · exact Or.inl e.symm
    · rw [if_neg e, add_zero] at hi; exact Or.inr hi
  have ks : k ∈ s := Finset.mem_insert_self _ _
  have others : ∏ i ∈ s.erase k, α i ^ (m + Finsupp.single k 1 : κ →₀ ℕ) i / √(((m + Finsupp.single k 1 : κ →₀ ℕ) i).factorial) = ∏ i ∈ s.erase k, α i ^ m i / √((m i).factorial) :=
    Finset.prod_congr rfl fun i hi => by rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hi), add_zero]
  rw [h1, h2, ← Finset.mul_prod_erase s _ ks, ← Finset.mul_prod_erase s _ ks, others, Finsupp.add_apply, Finsupp.single_eq_same, Nat.factorial_succ, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _), pow_succ]
  have a : √((m k + 1 : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have b : √((m k).factorial : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast (m k).factorial_pos)).ne'
  field_simp

theorem amp_down (α : κ → ℝ) (m : κ →₀ ℕ) (k : κ) : √(m k) * (α k * amp α (m - Finsupp.single k 1)) = m k * amp α m := by
  by_cases h : m k = 0
  · rw [h]; simp
  have le : Finsupp.single k 1 ≤ m := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr h)
  have u := amp_up α (m - Finsupp.single k 1) k
  have e : (m - Finsupp.single k 1 : κ →₀ ℕ) k + 1 = m k := by rw [Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
  rw [tsub_add_cancel_of_le le, e] at u
  rw [← u, ← mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg _)]

theorem amp_sq (α : κ → ℝ) (m : κ →₀ ℕ) : amp α m ^ 2 = m.prod fun k j => (α k ^ 2) ^ j / j.factorial := by
  rw [amp, Finsupp.prod, Finsupp.prod, ← Finset.prod_pow]
  exact Finset.prod_congr rfl fun k _ => by rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _), ← pow_mul, ← pow_mul, mul_comm]

/-- **The squares of the amplitudes have a finite sum over all patterns**, if the squares of the `α k` have a finite sum over all waves. -/
theorem amp_adds {α : κ → ℝ} (hα : Summable fun k => α k ^ 2) : Summable fun m : κ →₀ ℕ => amp α m ^ 2 := by
  classical
  refine summable_of_sum_le (c := Real.exp (∑' k, α k ^ 2)) (fun _ => sq_nonneg _) fun t => ?_
  set s : Finset κ := t.biUnion Finsupp.support with hs
  set N := t.sup total with hN
  set r : (κ →₀ ℕ) → (s → ℕ) := fun m k => m k with hr
  set G : (s → ℕ) → ℝ := fun p => ∏ k : s, (α k ^ 2) ^ p k / (p k).factorial with hG
  have sub : ∀ m ∈ t, m.support ⊆ s := fun m hm => Finset.subset_biUnion_of_mem Finsupp.support hm
  have val : ∀ m ∈ t, amp α m ^ 2 = G (r m) := fun m hm => by
    rw [amp_sq, Finsupp.prod_of_support_subset m (sub m hm) _ fun i _ => by simp, ← Finset.prod_coe_sort]
  have inj : Set.InjOn r t := fun m hm m' hm' e => Finsupp.ext fun k => by
    by_cases h : k ∈ s
    · exact congrFun e ⟨k, h⟩
    · rw [Finsupp.notMem_support_iff.mp fun q => h (sub m hm q), Finsupp.notMem_support_iff.mp fun q => h (sub m' hm' q)]
  have G0 : ∀ p, 0 ≤ G p := fun p => Finset.prod_nonneg fun k _ => by positivity
  rw [Finset.sum_congr rfl val, ← Finset.sum_image (f := G) inj]
  have inside : t.image r ⊆ Fintype.piFinset fun _ : s => Finset.range (N + 1) := fun p hp => by
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hp
    exact Fintype.mem_piFinset.mpr fun k => Finset.mem_range.mpr (Nat.lt_succ_of_le ((le_total m k).trans (Finset.le_sup (f := total) hm)))
  refine (Finset.sum_le_sum_of_subset_of_nonneg inside fun p _ _ => G0 p).trans ?_
  rw [hG, ← Finset.prod_univ_sum (fun _ : s => Finset.range (N + 1)) fun (k : s) j => (α k ^ 2) ^ j / (j.factorial : ℝ)]
  have each : ∏ k : s, ∑ j ∈ Finset.range (N + 1), (α k ^ 2) ^ j / (j.factorial : ℝ) ≤ ∏ k : s, Real.exp (α k ^ 2) :=
    Finset.prod_le_prod (fun k _ => Finset.sum_nonneg fun j _ => by positivity) fun k _ => Real.sum_le_exp_of_nonneg (sq_nonneg (α k)) (N + 1)
  refine each.trans ?_
  rw [← Real.exp_sum, Real.exp_le_exp, Finset.sum_coe_sort s fun k => α k ^ 2]
  exact hα.sum_le_tsum s fun k _ => sq_nonneg _

/-- The mean number of quanta is finite as well. -/
theorem amp_mean {α : κ → ℝ} (hα : Summable fun k => α k ^ 2) : Summable fun m : κ →₀ ℕ => (total m : ℝ) * amp α m ^ 2 := by
  have a := amp_adds (α := fun k => √2 * α k) (by simpa only [mul_pow] using hα.mul_left _)
  refine a.of_nonneg_of_le (fun m => by positivity) fun m => ?_
  have e : amp (fun k => √2 * α k) m ^ 2 = 2 ^ total m * amp α m ^ 2 := by
    rw [amp_sq, amp_sq, total, Finsupp.prod, Finsupp.prod, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k _ => by rw [mul_pow, Real.sq_sqrt zero_le_two, mul_pow, mul_div_assoc]
  rw [e]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.lt_two_pow_self).le) (sq_nonneg _)

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] {k₀ : κ}

/-- The sum of the squares of all amplitudes. -/
noncomputable def weight (α : κ → ℝ) : ℝ := ∑' m : κ →₀ ℕ, amp α m ^ 2

theorem weight_pos {α : κ → ℝ} (hα : Summable fun k => α k ^ 2) : 0 < weight α :=
  (amp_adds hα).tsum_pos (fun _ => sq_nonneg _) 0 (by rw [amp_zero]; norm_num)

/-- **One wave with its matter, and all other waves as classical waves beside them.** The wave `k₀` and the matter are in the state `φ`. -/
noncomputable def coat (α : Others k₀ → ℝ) (φ : ℕ → W) (q : κ →₀ ℕ) : W := (((√(weight α))⁻¹ * amp α (q.subtypeDomain (· ≠ k₀)) : ℝ) : ℂ) • φ (q k₀)

theorem coat_join (α : Others k₀ → ℝ) (φ : ℕ → W) (n : ℕ) (m : Others k₀ →₀ ℕ) : coat α φ (join n m) = (((√(weight α))⁻¹ * amp α m : ℝ) : ℂ) • φ n := by
  rw [coat, join_own]
  congr 4
  exact Finsupp.ext fun k => join_other n m k

/-- Sums over all patterns of a state of this kind. -/
theorem coat_sum {α : Others k₀ → ℝ} (hα : Summable fun k => α k ^ 2) {φ : ℕ → W} {c : ℕ → ℝ} (c0 : ∀ n, 0 ≤ c n) {T : ℝ} (h : HasSum (fun n => c n * ‖φ n‖ ^ 2) T) : HasSum (fun q : κ →₀ ℕ => c (q k₀) * ‖coat α φ q‖ ^ 2) T := by
  have Z := weight_pos hα
  have a : HasSum (fun m => (weight α)⁻¹ * amp α m ^ 2) 1 := by
    have := (amp_adds hα).hasSum.mul_left (weight α)⁻¹
    rwa [show ∑' m, amp α m ^ 2 = weight α from rfl, inv_mul_cancel₀ Z.ne'] at this
  have p := h.mul a (h.summable.mul_of_nonneg a.summable (fun n => mul_nonneg (c0 n) (sq_nonneg _)) fun m => by positivity)
  rw [mul_one] at p
  rw [← (apart (k₀ := k₀)).hasSum_iff]
  have e : ((fun q : κ →₀ ℕ => c (q k₀) * ‖coat α φ q‖ ^ 2) ∘ (apart (k₀ := k₀))) = fun x => c x.1 * ‖φ x.1‖ ^ 2 * ((weight α)⁻¹ * amp α x.2 ^ 2) := funext fun x => by
    show c (join x.1 x.2 k₀) * ‖coat α φ (join x.1 x.2)‖ ^ 2 = _
    rw [join_own, coat_join, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, mul_pow, inv_pow, Real.sq_sqrt Z.le]
    ring
  rw [e]
  exact p

theorem total_join (n : ℕ) (m : Others k₀ →₀ ℕ) : total (join n m) = n + total m := by
  classical
  rw [join, total, Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl, Finsupp.sum_single_index rfl, add_comm]
  congr 1
  exact Finsupp.sum_embDomain

/-- The mean number of all quanta is finite. -/
theorem coat_quanta {α : Others k₀ → ℝ} (hα : Summable fun k => α k ^ 2) {φ : ℕ → W} (one : Summable fun n => ‖φ n‖ ^ 2) (mean : Summable fun n : ℕ => (n : ℝ) * ‖φ n‖ ^ 2) : Summable fun q : κ →₀ ℕ => (total q : ℝ) * ‖coat α φ q‖ ^ 2 := by
  have Z := weight_pos hα
  have a := ((mean.mul_of_nonneg (amp_adds hα) (fun n => by positivity) fun m => sq_nonneg _).add (one.mul_of_nonneg (amp_mean hα) (fun n => sq_nonneg _) fun m => by positivity)).mul_left (weight α)⁻¹
  rw [← (apart (k₀ := k₀)).summable_iff]
  refine a.congr fun x => ?_
  show _ = (total (join x.1 x.2) : ℝ) * ‖coat α φ (join x.1 x.2)‖ ^ 2
  rw [total_join, coat_join, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, mul_pow, inv_pow, Real.sq_sqrt Z.le]
  push_cast
  ring

theorem energy_sum (f : κ → ℝ) (m : κ →₀ ℕ) : HasSum (fun k => (m k : ℝ) * f k) (energy f m) :=
  hasSum_sum_of_ne_finset_zero fun k hk => by rw [Finsupp.notMem_support_iff.mp hk, Nat.cast_zero, zero_mul]

variable [CompleteSpace W]

/-- What the other waves do to a state of this kind: they only add a number to the energy. -/
theorem coat_acts {f : Others k₀ → ℝ} {α : Others k₀ → ℝ} (hα : Summable fun k => α k ^ 2) (hf : Summable fun k => (f k * α k) ^ 2) {B : Others k₀ → W →L[ℂ] W} (hB : ∀ k, B k = ((-(f k * α k) : ℝ) : ℂ) • 1) (φ : ℕ → W) (n : ℕ) (m : Others k₀ →₀ ℕ) :
    Openfield.acts B (fun m => coat α φ (join n m)) m = ((-(energy f m + ∑' k, f k * α k ^ 2) : ℝ) : ℂ) • coat α φ (join n m) := by
  have fa : Summable fun k => f k * α k ^ 2 := by
    refine Summable.of_norm_bounded (Lightclock.products (a := fun k => |f k * α k|) (b := fun k => |α k|) (by simpa only [sq_abs] using hf) (by simpa only [sq_abs] using hα) (fun _ => abs_nonneg _) fun _ => abs_nonneg _) fun k => ?_
    rw [Real.norm_eq_abs, ← abs_mul]
    exact le_of_eq (congrArg _ (by ring))
  have s := (((energy_sum f m).add fa.hasSum).neg.mul_right ((√(weight α))⁻¹ * amp α m))
  have t := ((Complex.hasSum_ofReal.mpr s).smul_const (φ n)).tsum_eq
  have star1 : ∀ r : ℝ, adjoint ((r : ℂ) • (1 : W →L[ℂ] W)) = (r : ℂ) • 1 := fun r => by rw [LinearIsometryEquiv.map_smulₛₗ, Complex.conj_ofReal, ← star_eq_adjoint, star_one]
  rw [coat_join, smul_smul, ← Complex.ofReal_mul, ← t, Openfield.acts]
  refine tsum_congr fun k => ?_
  have up := amp_up α m k
  have down := amp_down α m k
  simp only [coat_join, hB, star1, ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply, smul_smul, ← Complex.ofReal_mul, ← add_smul, ← Complex.ofReal_add]
  congr 2
  linear_combination (-(f k) * (√(weight α))⁻¹) * down - f k * α k * (√(weight α))⁻¹ * up

/-- **Infinitely many waves can act on the matter without an end to the state.** Take any state of the matter and the wave `k₀` with one exact energy. Let every other wave `k` act on the matter with the strength `f k α k` that is the same for all states of the matter. The strengths may be zero for some waves. Then there is a state of the whole with one exact energy. -/
theorem dressed {f : κ → ℝ} {R : ℝ → W ≃ₗᵢ[ℂ] W} {A : κ → W →L[ℂ] W} {E : ℝ} {φ : ℕ → W} (hA : Summable fun k => ‖A k‖ ^ 2) {α : Others k₀ → ℝ} (hα : Summable fun k => α k ^ 2) (hf : Summable fun k : Others k₀ => (f k * α k) ^ 2) (hB : ∀ k : Others k₀, A k = ((-(f k * α k) : ℝ) : ℂ) • 1) (st : Rests (f k₀) R (A k₀) E φ) :
    Still f R A (E - ∑' k : Others k₀, f k * α k ^ 2) (coat α φ) := by
  have one : HasSum (fun q : κ →₀ ℕ => ‖coat α φ q‖ ^ 2) 1 := by
    have := coat_sum hα (fun _ => zero_le_one) (φ := φ) (c := fun _ => 1) (T := 1) (by simpa only [one_mul] using st.one)
    simpa only [one_mul] using this
  refine ⟨one, fun q s => ?_⟩
  obtain ⟨⟨n, m⟩, rfl⟩ := (apart (k₀ := k₀)).surjective q
  show HasDerivAt (fun s => turn ((energy f (join n m) - (E - ∑' k : Others k₀, f k * α k ^ 2)) * s) • (R s).symm (coat α φ (join n m))) (-Complex.I • turn ((energy f (join n m) - (E - ∑' k : Others k₀, f k * α k ^ 2)) * s) • (R s).symm (Openfield.acts A (coat α φ) (join n m))) s
  rw [acts_join hA one.summable, coat_acts hα hf hB, energy_join]
  set σ := ∑' k : Others k₀, f k * α k ^ 2
  set e := energy (fun k : Others k₀ => f k) m
  set z : ℂ := (((√(weight α))⁻¹ * amp α m : ℝ) : ℂ) with hz
  have c : ∀ n, coat α φ (join n m) = z • φ n := fun n => coat_join α φ n m
  have k := ((Anyroom.turn_moves (e + σ) s).smul (st.rule n s)).const_smul z
  have tt : ∀ s, turn ((f k₀ * n + e - (E - σ)) * s) = turn ((e + σ) * s) * turn ((f k₀ * n - E) * s) := fun s => by rw [← turn_add]; congr 1; ring
  simp only [c, tt]
  refine (k.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  · simp only [Blockforce.acts, map_smul, map_add]
    push_cast
    module
  · show _ = z • (turn ((e + σ) * s) • (turn ((f k₀ * n - E) * s) • (R s).symm (φ n)))
    dsimp only
    rw [map_smul, smul_smul, smul_smul, smul_smul]
    congr 1
    ring

#print axioms amp_zero
#print axioms amp_up
#print axioms amp_down
#print axioms amp_sq
#print axioms amp_adds
#print axioms amp_mean
#print axioms weight_pos
#print axioms coat_join
#print axioms coat_sum
#print axioms total_join
#print axioms coat_quanta
#print axioms energy_sum
#print axioms coat_acts
#print axioms dressed
end Opencoat
