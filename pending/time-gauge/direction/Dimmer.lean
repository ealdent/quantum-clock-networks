import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum

/- **A direction for ever, but fainter and fainter.** If the clock does not act on the rest, a universe without change comes back, and nothing in it grows for ever. This page asks what is possible if they do act on each other. The universe never changes, its state has a finite length, and it contains an endless row of moments. Then the moments must have less and less weight: the chance to find oneself at a late moment goes to zero. With this price an endless row of moments with a direction is possible. The page writes down a law of motion, by which each moment is tied to the next one only. It has one unchanging state, and in this state the records become more without end. -/
namespace Dimmer
open scoped InnerProductSpace ComplexConjugate
open Filter Topology

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- **The weights add up to at most the whole.** `e n` are the moments, each with length one. -/
theorem share {e : ℕ → V} (he : Orthonormal ℂ e) (Ψ : V) : Summable fun n => ‖⟪e n, Ψ⟫_ℂ‖ ^ 2 := he.inner_products_summable Ψ

/-- **Late moments are unlikely.** In a state of finite length the weights of an endless row of moments go to zero. -/
theorem fades {e : ℕ → V} (he : Orthonormal ℂ e) (Ψ : V) : Tendsto (fun n => ‖⟪e n, Ψ⟫_ℂ‖ ^ 2) atTop (𝓝 0) := (share he Ψ).tendsto_atTop_zero

/-- **So an endless row of equal moments does not exist** in a state of finite length. -/
theorem unequal {e : ℕ → V} (he : Orthonormal ℂ e) (Ψ : V) {w : ℝ} (same : ∀ n, ‖⟪e n, Ψ⟫_ℂ‖ ^ 2 = w) : w = 0 := by
  have h := fades he Ψ
  simp only [same] at h
  exact tendsto_nhds_unique tendsto_const_nhds h

/-- The weight of the moment `n`, as an amplitude. -/
noncomputable def c (n : ℕ) : ℝ := (1 / 2) ^ n

theorem c_pos (n : ℕ) : 0 < c n := by unfold c; positivity

theorem c_sum : Summable c := summable_geometric_of_lt_one (by norm_num) (by norm_num)

/-- The state of the universe. -/
noncomputable def whole (e : ℕ → V) : V := ∑' n, (c n : ℂ) • e n

/-- What ties the moment `n` to the next one. -/
noncomputable def tie (e : ℕ → V) (n : ℕ) : V := (c (n + 1) : ℂ) • e n - (c n : ℂ) • e (n + 1)

variable [CompleteSpace V]

theorem whole_sum {e : ℕ → V} (he : Orthonormal ℂ e) : HasSum (fun n => (c n : ℂ) • e n) (whole e) := by
  refine Summable.hasSum (Summable.of_norm ?_)
  have : (fun n => ‖(c n : ℂ) • e n‖) = c := funext fun n => by rw [norm_smul, he.1, mul_one, Complex.norm_real, Real.norm_of_nonneg (c_pos n).le]
  rw [this]
  exact c_sum

/-- The moment `n` is in the state with the weight `c n`. -/
theorem weight {e : ℕ → V} (he : Orthonormal ℂ e) (n : ℕ) : ⟪e n, whole e⟫_ℂ = c n := by
  have h := (whole_sum he).mapL (innerSL ℂ (e n))
  simp only [innerSL_apply, inner_smul_right] at h
  refine h.unique ?_
  convert hasSum_ite_eq n (c n : ℂ) using 1
  funext m
  split_ifs with g
  · subst g
    rw [inner_self_eq_norm_sq_to_K, he.1]
    simp
  · rw [he.2 (Ne.symm g), mul_zero]

/-- One term of the energy. It acts on two neighbouring moments. -/
noncomputable def term (e : ℕ → V) (n : ℕ) : V →L[ℂ] V := (c n : ℂ) • (innerSL ℂ (tie e n)).smulRight (tie e n)

/-- The energy of the universe. -/
noncomputable def energy (e : ℕ → V) : V →L[ℂ] V := ∑' n, term e n

theorem c_le (n : ℕ) : c n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)

omit [CompleteSpace V] in
theorem tie_norm {e : ℕ → V} (he : Orthonormal ℂ e) (n : ℕ) : ‖tie e n‖ ≤ 2 := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_smul, he.1, he.1, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (c_pos _).le, Real.norm_of_nonneg (c_pos _).le]
  linarith [c_le n, c_le (n + 1)]

theorem energy_sum {e : ℕ → V} (he : Orthonormal ℂ e) : HasSum (term e) (energy e) := by
  refine Summable.hasSum (Summable.of_norm_bounded (c_sum.mul_right 4) fun n => ?_)
  rw [term, norm_smul, Complex.norm_real, Real.norm_of_nonneg (c_pos n).le]
  refine mul_le_mul_of_nonneg_left ?_ (c_pos n).le
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x => ?_
  rw [ContinuousLinearMap.smulRight_apply, innerSL_apply, norm_smul]
  have t := tie_norm he n
  have t0 := norm_nonneg (tie e n)
  calc _ ≤ ‖tie e n‖ * ‖x‖ * ‖tie e n‖ := by gcongr; exact norm_inner_le_norm _ _
    _ ≤ 2 * ‖x‖ * 2 := by gcongr
    _ = 4 * ‖x‖ := by ring

/-- What the energy is in the state `x`: a sum of squares. -/
theorem energy_is {e : ℕ → V} (he : Orthonormal ℂ e) (x y : V) : HasSum (fun n => (c n : ℂ) * (⟪x, tie e n⟫_ℂ * ⟪tie e n, y⟫_ℂ)) ⟪x, energy e y⟫_ℂ := by
  have h := ((energy_sum he).mapL (ContinuousLinearMap.apply ℂ V y)).mapL (innerSL ℂ x)
  simp only [innerSL_apply, ContinuousLinearMap.apply_apply] at h
  convert h using 1
  funext n
  rw [term, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply, inner_smul_right, inner_smul_right]
  ring

theorem square {e : ℕ → V} (he : Orthonormal ℂ e) (x : V) : HasSum (fun n => c n * ‖⟪tie e n, x⟫_ℂ‖ ^ 2) (⟪x, energy e x⟫_ℂ).re := by
  have h := (energy_is he x x).mapL Complex.reCLM
  convert h using 1
  funext n
  rw [Complex.reCLM_apply, Complex.re_ofReal_mul, ← inner_conj_symm x (tie e n), mul_comm (conj _), Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- The energy is a proper one: it gives the same on both sides, and it is never negative. -/
theorem proper {e : ℕ → V} (he : Orthonormal ℂ e) : (∀ x y, ⟪energy e x, y⟫_ℂ = ⟪x, energy e y⟫_ℂ) ∧ ∀ x, 0 ≤ (⟪x, energy e x⟫_ℂ).re := by
  refine ⟨fun x y => ?_, fun x => (square he x).nonneg fun n => mul_nonneg (c_pos n).le (sq_nonneg _)⟩
  have a := (energy_is he y x).mapL Complex.conjCLE.toContinuousLinearMap
  have b := energy_is he x y
  rw [← inner_conj_symm]
  refine HasSum.unique ?_ b
  convert a using 1
  funext n
  simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, map_mul, Complex.conj_ofReal, inner_conj_symm]
  ring

/-- The state has nothing along the ties. -/
theorem tied {e : ℕ → V} (he : Orthonormal ℂ e) (n : ℕ) : ⟪tie e n, whole e⟫_ℂ = 0 := by
  rw [tie, inner_sub_left, inner_smul_left, inner_smul_left, weight he, weight he, Complex.conj_ofReal, Complex.conj_ofReal]
  ring

/-- **The universe never changes.** Its state has the energy zero. -/
theorem still {e : ℕ → V} (he : Orthonormal ℂ e) : energy e (whole e) = 0 := by
  refine ext_inner_left ℂ fun x => ?_
  rw [inner_zero_right]
  refine (energy_is he x (whole e)).unique ?_
  simp only [tied he, mul_zero]
  exact hasSum_zero

/-- **The law leaves no other row.** In every state without energy, the moments have the same weights, up to one common number. -/
theorem forced {e : ℕ → V} (he : Orthonormal ℂ e) {x : V} (hx : energy e x = 0) (n : ℕ) : ⟪e n, x⟫_ℂ = c n * ⟪e 0, x⟫_ℂ := by
  have z : ∀ n, ⟪tie e n, x⟫_ℂ = 0 := fun n => by
    have h := square he x
    rw [hx, inner_zero_right, Complex.zero_re] at h
    have := (hasSum_zero_iff_of_nonneg fun n => mul_nonneg (c_pos n).le (sq_nonneg ‖⟪tie e n, x⟫_ℂ‖)).mp h
    have k := congrFun this n
    simp only [Pi.zero_apply] at k
    exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp ((mul_eq_zero.mp k).resolve_left (c_pos n).ne'))
  induction n with
  | zero => simp [c]
  | succ n ih =>
    have h := z n
    rw [tie, inner_sub_left, inner_smul_left, inner_smul_left, Complex.conj_ofReal, Complex.conj_ofReal, ih] at h
    have cn : (c n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (c_pos n).ne'
    refine mul_left_cancel₀ cn ?_
    linear_combination -h

/-- The question whether the record `i` is there. It is there from the moment `i` on. -/
noncomputable def record (e : ℕ → V) (i : ℕ) : V →L[ℂ] V := 1 - ∑ n ∈ Finset.range i, (innerSL ℂ (e n)).smulRight (e n)

omit [CompleteSpace V] in
theorem record_at {e : ℕ → V} (he : Orthonormal ℂ e) (i n : ℕ) : record e i (e n) = if i ≤ n then e n else 0 := by
  have h : ∑ m ∈ Finset.range i, ((innerSL ℂ (e m)).smulRight (e m)) (e n) = if n < i then e n else 0 := by
    simp only [ContinuousLinearMap.smulRight_apply, innerSL_apply]
    split_ifs with g
    · rw [Finset.sum_eq_single n (fun m _ hm => by rw [he.2 hm, zero_smul]) (fun k => absurd (Finset.mem_range.mpr g) k), inner_self_eq_norm_sq_to_K, he.1]
      simp
    · exact Finset.sum_eq_zero fun m hm => by rw [he.2 (show m ≠ n by rintro rfl; exact g (Finset.mem_range.mp hm)), zero_smul]
  rw [record, ContinuousLinearMap.sub_apply, ContinuousLinearMap.sum_apply, h, ContinuousLinearMap.one_apply]
  by_cases g : i ≤ n
  · rw [if_pos g, if_neg (not_lt.mpr g), sub_zero]
  · rw [if_neg g, if_pos (not_le.mp g), sub_self]

/-- **Earlier and later without end.** In the one unchanging state, the record `i` comes with every record `j` exactly if `i` is not later than `j`. There are infinitely many records. -/
theorem before {e : ℕ → V} (he : Orthonormal ℂ e) (i j : ℕ) : record e i (record e j (whole e)) = record e j (whole e) ↔ i ≤ j := by
  have a : HasSum (fun n => (c n : ℂ) • record e j (e n)) (record e j (whole e)) := by simpa using (whole_sum he).mapL (record e j)
  have b : HasSum (fun n => (c n : ℂ) • record e i (record e j (e n))) (record e i (record e j (whole e))) := by simpa using a.mapL (record e i)
  constructor
  · intro h
    by_contra g
    have g' : j < i := not_le.mp g
    have p : ∀ k, ⟪e j, record e k (whole e)⟫_ℂ = if k ≤ j then (c j : ℂ) else 0 := fun k => by
      rw [record, ContinuousLinearMap.sub_apply, ContinuousLinearMap.sum_apply, ContinuousLinearMap.one_apply, inner_sub_right, inner_sum, weight he]
      simp only [ContinuousLinearMap.smulRight_apply, innerSL_apply, inner_smul_right, weight he]
      by_cases q : k ≤ j
      · rw [if_pos q, Finset.sum_eq_zero, sub_zero]
        intro m hm
        rw [he.2 (show j ≠ m by rintro rfl; exact not_lt.mpr q (Finset.mem_range.mp hm)), mul_zero]
      · rw [if_neg q, Finset.sum_eq_single j (fun m _ hm => by rw [he.2 hm.symm, mul_zero]) (fun r => absurd (Finset.mem_range.mpr (not_le.mp q)) r), inner_self_eq_norm_sq_to_K, he.1]
        simp
    have l : record e i (record e j (whole e)) = record e i (whole e) := by
      refine b.unique ?_
      have d : HasSum (fun n => (c n : ℂ) • record e i (e n)) (record e i (whole e)) := by simpa using (whole_sum he).mapL (record e i)
      convert d using 1
      funext n
      rw [record_at he j n]
      by_cases q : j ≤ n
      · rw [if_pos q]
      · rw [if_neg q, map_zero, record_at he i n, if_neg (fun r => q (g'.le.trans r))]
    have u := congrArg (fun v => ⟪e j, v⟫_ℂ) (l.symm.trans h)
    simp only [p] at u
    rw [if_neg g, if_pos le_rfl] at u
    exact (Complex.ofReal_ne_zero.mpr (c_pos j).ne') u.symm
  · intro h
    refine b.unique ?_
    convert a using 1
    funext n
    rw [record_at he j n]
    split_ifs with q
    · rw [record_at he i n, if_pos (h.trans q)]
    · rw [map_zero]

/-- **A direction for ever is possible, at this price.** There is an energy that is never negative and a state of finite length that it does not change. No other state with an endless row of these moments fits. The state alone says which moment is earlier, for infinitely many moments. And the weights of the moments go to zero. -/
theorem possible {e : ℕ → V} (he : Orthonormal ℂ e) : whole e ≠ 0 ∧ energy e (whole e) = 0 ∧ (∀ x, 0 ≤ (⟪x, energy e x⟫_ℂ).re) ∧ (∀ x, energy e x = 0 → ∀ n, ⟪e n, x⟫_ℂ = c n * ⟪e 0, x⟫_ℂ) ∧ (∀ i j, record e i (record e j (whole e)) = record e j (whole e) ↔ i ≤ j) ∧
    Tendsto (fun n => ‖⟪e n, whole e⟫_ℂ‖ ^ 2) atTop (𝓝 0) :=
  ⟨fun h => by
    have w := weight he 0
    rw [h, inner_zero_right] at w
    exact (Complex.ofReal_ne_zero.mpr (c_pos 0).ne') w.symm, still he, (proper he).2, fun _ hx n => forced he hx n, before he, fades he _⟩

#print axioms share
#print axioms fades
#print axioms unequal
#print axioms c_pos
#print axioms c_sum
#print axioms whole_sum
#print axioms weight
#print axioms c_le
#print axioms tie_norm
#print axioms energy_sum
#print axioms energy_is
#print axioms square
#print axioms proper
#print axioms tied
#print axioms still
#print axioms forced
#print axioms record_at
#print axioms before
#print axioms possible
end Dimmer
