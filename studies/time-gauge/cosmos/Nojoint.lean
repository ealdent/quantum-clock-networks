import Strongweak
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.SpecialFunctions.Exp

/- **If neighbours act on each other, one equation without time for each place leaves no state.**

The theorems of this study on time at each place are about states that obey one equation without time at each of finitely many places. `Placestates` has such states for places that do not act on each other, and `Jointstates` for two places with an energy of the difference that does not depend on the sizes. This file is about a field on a lattice that stores energy in the differences between neighbours, with a factor that depends on the size of the place, as in relativity. Each place `x` has a size `a x` (its logarithm) and a field `f x`. The equation of the place `x` is

`K⁻² (- ∂²/∂(a x)² + ∂²/∂(f x)²) Ψ = (U x + w (a x) ∑ (f x - f y)²) Ψ + 2 K⁻¹ E x Ψ`,

with the sum over the neighbours `y` of `x`. `U x` and the energy `E x` of the content depend only on the variables of the place `x`. In relativity `w a = exp (4 a)`.

**What is proved.**
1. Let `x` and `y` be neighbours, let `E x` and `E y` be continuous and commute, and let no two sizes have the same factor `w`. If `Ψ` has continuous slopes up to second order and solves the equations of `x` and of `y`, then `Ψ = 0` (`no_joint`). `U` and `w` can be any functions, also without continuity. Nothing is asked of the other places. `no_joint_gravity` is the case `w a = exp (4 a)` on a lattice with at least one pair of neighbours.
2. The same holds if `Ψ` is only continuous and obeys the two equations in the weak form of `Anylaw` in every compact set (`no_joint_weak`, `no_joint_gravity_weak`). Here `U` and `w` are continuous.
3. Both are also proved on an open set that does not limit the fields of `x` and `y`, for example for sizes in an interval. In any open set the state is zero near each point with equal fields and different factors (`no_joint_near`), and at each point that a certain straight line joins, inside the set, with a point of equal fields (`solved_reached`, `obeyed_reached`).
4. For any two equations `∑ σ ∂²Ψ = P Ψ` and `∑ τ ∂²Ψ = Q Ψ` with constant `σ`, `τ` and potentials with two continuous slopes, a joint state obeys `2 ∑ (σ ∂Q - τ ∂P) ∂Ψ + (∑ σ ∂²Q - ∑ τ ∂²P) Ψ = 0` (`crossing`). So it is zero where the first factors vanish and the second does not (`crossing_zero`).

**How.** One equation after the other, in both orders, leaves (`left_pair`)

`(w (a y) - w (a x)) Ψ + 2 (f x - f y) (w (a y) ∂/∂(f x) + w (a x) ∂/∂(f y)) Ψ = 0`.

This is first shown in the weak form, so no slopes of `Ψ` of higher order are needed. Along the line `f x = g + w (a y) s`, `f y = g + w (a x) s` it says that `2 s Ψ` changes by the sum of `Ψ` over `s` (`slanted`). A function that is bounded near `s = 0` and obeys this is zero (`dies`).

**What this does not show.** This is only a model. Each place is an even patch with a size and one field. The differences of the sizes between neighbours are left out, and so are the momentum rules. There are finitely many places. Nothing is said about states that obey the equations up to an error, or about other equations on the lattice that do have joint states. It matters that the factor differs from size to size: if it is the same number at both places there are joint states (`Jointstates`). In a set that limits the fields it is not shown that the state is zero everywhere. If two sizes are nearly equal, the line meets the points of equal fields far away, so a ball around a point with equal fields is not enough for this proof. -/
namespace Nojoint
open scoped InnerProductSpace
open MeasureTheory Set Topology Function Manyheavy Movingwave Anylaw Strongweak

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-! ### Part A. Functions one multiplies with -/

/-- The second slopes along the axes, added up with the factors `σ`. -/
noncomputable def twice (σ : ι → ℝ) (f₂ : ι → ι → (ι → ℝ) → ℂ) (q : ι → ℝ) : ℂ := ∑ i, (σ i : ℂ) * f₂ i i q

/-- The slopes of two functions, multiplied with each other and added up with the factors `σ`. -/
noncomputable def both (σ : ι → ℝ) (f₁ g₁ : ι → (ι → ℝ) → ℂ) (q : ι → ℝ) : ℂ := ∑ i, (σ i : ℂ) * (f₁ i q * g₁ i q)

/-- A function with continuous slopes up to second order. -/
structure Nice (χ : (ι → ℝ) → ℂ) (χ₁ : ι → (ι → ℝ) → ℂ) (χ₂ : ι → ι → (ι → ℝ) → ℂ) : Prop where
  cont : Continuous χ
  cont₁ : ∀ i, Continuous (χ₁ i)
  cont₂ : ∀ i j, Continuous (χ₂ i j)
  slope : ∀ i, Slope (along i) χ (χ₁ i)
  slope₁ : ∀ i j, Slope (along j) (χ₁ i) (χ₂ i j)

/-- **The equation in the weak form, for a metric that is constant and diagonal.** `S q` is everything that stands on the other side. -/
def Weakly (σ : ι → ℝ) (S : (ι → ℝ) → W →L[ℂ] W) (k : Set (ι → ℝ)) (Ψ : (ι → ℝ) → W) : Prop :=
  ∀ f f₁ f₂, Test k f f₁ f₂ → ∫ q, twice σ f₂ q • Ψ q = ∫ q, f q • S q (Ψ q)

/-- `A` does not depend on the variables in `J`. -/
def Free {Y : Type*} (J : Set ι) (A : (ι → ℝ) → Y) : Prop := ∀ p q, (∀ i ∉ J, p i = q i) → A p = A q

omit [Fintype ι] [DecidableEq ι] in
theorem slope_times {e : ι → ℝ} {f f' c c' : (ι → ℝ) → ℂ} (df : Slope e f f') (dc : Slope e c c') : Slope e (fun q => f q * c q) fun q => f' q * c q + f q * c' q := fun q => by
  have := (df q).mul (dc q)
  simp only [zero_smul, add_zero] at this
  exact this

omit [Fintype ι] in
/-- A test function times a function with two slopes is a test function. -/
theorem times {k : Set (ι → ℝ)} {f χ : (ι → ℝ) → ℂ} {f₁ χ₁ : ι → (ι → ℝ) → ℂ} {f₂ χ₂ : ι → ι → (ι → ℝ) → ℂ} (t : Test k f f₁ f₂) (n : Nice χ χ₁ χ₂) :
    Test k (fun q => f q * χ q) (fun i q => f₁ i q * χ q + f q * χ₁ i q) (fun i j q => (f₂ i j q * χ q + f₁ i q * χ₁ j q) + (f₁ j q * χ₁ i q + f q * χ₂ i j q)) where
  cont := t.cont.mul n.cont
  cont₁ i := ((t.cont₁ i).mul n.cont).add (t.cont.mul (n.cont₁ i))
  cont₂ i j := (((t.cont₂ i j).mul n.cont).add ((t.cont₁ i).mul (n.cont₁ j))).add (((t.cont₁ j).mul (n.cont₁ i)).add (t.cont.mul (n.cont₂ i j)))
  zero q hq := by simp [t.zero q hq]
  zero₁ i q hq := by simp [t.zero q hq, t.zero₁ i q hq]
  zero₂ i j q hq := by simp [t.zero q hq, t.zero₁ i q hq, t.zero₁ j q hq, t.zero₂ i j q hq]
  slope i := slope_times (t.slope i) (n.slope i)
  slope₁ i j := fun q => (slope_times (t.slope₁ i j) (n.slope j) q).add (slope_times (t.slope j) (n.slope₁ i j) q)

omit [DecidableEq ι] in
/-- The second slopes of a product. -/
theorem twice_times (σ : ι → ℝ) (f χ : (ι → ℝ) → ℂ) (f₁ χ₁ : ι → (ι → ℝ) → ℂ) (f₂ χ₂ : ι → ι → (ι → ℝ) → ℂ) (q : ι → ℝ) :
    twice σ (fun i j q => (f₂ i j q * χ q + f₁ i q * χ₁ j q) + (f₁ j q * χ₁ i q + f q * χ₂ i j q)) q = twice σ f₂ q * χ q + (2 * both σ f₁ χ₁ q + f q * twice σ χ₂ q) := by
  simp only [twice, both, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- A function with two orders has two slopes. -/
theorem nice_of {c : (ι → ℝ) → ℝ} (sc : ContDiff ℝ 2 c) : ∃ χ₁ χ₂, Nice (fun q => (c q : ℂ)) χ₁ χ₂ := by
  have s2 := sc.contDiffOn (s := univ)
  have s1 : ContDiffOn ℝ 1 c univ := s2.of_le one_le_two
  have s' : ∀ i, ContDiffOn ℝ 1 (fun p => fderiv ℝ c p (along i)) univ := fun i => slope_order (n := 1) isOpen_univ s2 i
  exact ⟨fun i q => ((fderiv ℝ c q (along i) : ℝ) : ℂ), fun i j q => ((fderiv ℝ (fun p => fderiv ℝ c p (along i)) q (along j) : ℝ) : ℂ),
    Complex.continuous_ofReal.comp sc.continuous, fun i => continuousOn_univ.mp (slope_cont isOpen_univ s1 i), fun i j => continuousOn_univ.mp (slope_cont isOpen_univ (s' i) j),
    fun i q => slope_real isOpen_univ s1 i q (mem_univ q), fun i j q => slope_real isOpen_univ (s' i) j q (mem_univ q)⟩

omit [Fintype ι] in
theorem free_slope {J : Set ι} {f f' : (ι → ℝ) → ℂ} (fr : Free J f) {i : ι} (hi : i ∈ J) (d : Slope (along i) f f') (q : ι → ℝ) : f' q = 0 := by
  have e : (fun t : ℝ => f (q + t • along i)) = fun _ => f q := funext fun t => fr _ _ fun j hj => by
    have : j ≠ i := fun h => hj (h ▸ hi)
    simp [along_other this]
  have := d q
  rw [e] at this
  exact this.unique (hasDerivAt_const _ _)

/-- A factor that does not depend on the variables of the equation can be taken out. -/
theorem twice_free {τ : ι → ℝ} {J : Set ι} (hJ : ∀ i, τ i ≠ 0 → i ∈ J) (f : (ι → ℝ) → ℂ) (f₁ : ι → (ι → ℝ) → ℂ) (f₂ : ι → ι → (ι → ℝ) → ℂ) {χ : (ι → ℝ) → ℂ} {χ₁ : ι → (ι → ℝ) → ℂ} {χ₂ : ι → ι → (ι → ℝ) → ℂ}
    (n : Nice χ χ₁ χ₂) (fr : Free J χ) (q : ι → ℝ) : twice τ (fun i j q => (f₂ i j q * χ q + f₁ i q * χ₁ j q) + (f₁ j q * χ₁ i q + f q * χ₂ i j q)) q = twice τ f₂ q * χ q := by
  have z : ∀ i ∈ J, ∀ q, χ₁ i q = 0 := fun i hi => free_slope fr hi (n.slope i)
  have z' : ∀ i ∈ J, χ₂ i i q = 0 := fun i hi => free_slope (J := J) (fun p p' _ => by rw [z i hi, z i hi]) hi (n.slope₁ i i) q
  have a : both τ f₁ χ₁ q = 0 := Finset.sum_eq_zero fun i _ => by
    by_cases h : τ i = 0
    · simp [h]
    · simp [z i (hJ i h)]
  have b : twice τ χ₂ q = 0 := Finset.sum_eq_zero fun i _ => by
    by_cases h : τ i = 0
    · simp [h]
    · simp [z' i (hJ i h)]
  rw [twice_times, a, b, mul_zero, mul_zero, add_zero, add_zero]

omit [DecidableEq ι] [InnerProductSpace ℂ W] in
theorem small {U k : Set (ι → ℝ)} (Uo : IsOpen U) (kc : IsCompact k) (kU : k ⊆ U) {g : (ι → ℝ) → W} (cg : ContinuousOn g U) (z : ∀ q ∉ k, g q = 0) : Integrable g :=
  (glue Uo kc kU cg z).integrable_of_hasCompactSupport (HasCompactSupport.intro kc z)

theorem twice_cont {k : Set (ι → ℝ)} {f : (ι → ℝ) → ℂ} {f₁ : ι → (ι → ℝ) → ℂ} {f₂ : ι → ι → (ι → ℝ) → ℂ} (t : Test k f f₁ f₂) (σ : ι → ℝ) : Continuous (twice σ f₂) :=
  continuous_finset_sum _ fun i _ => continuous_const.mul (t.cont₂ i i)

theorem twice_zero {k : Set (ι → ℝ)} {f : (ι → ℝ) → ℂ} {f₁ : ι → (ι → ℝ) → ℂ} {f₂ : ι → ι → (ι → ℝ) → ℂ} (t : Test k f f₁ f₂) (σ : ι → ℝ) {q : ι → ℝ} (hq : q ∉ k) : twice σ f₂ q = 0 :=
  Finset.sum_eq_zero fun i _ => by rw [t.zero₂ i i q hq, mul_zero]

/-! ### Part B. A factor that does not depend on the variables of the equation -/

/-- A smooth function of the variables outside `J` that is positive in a box with the middle `c`. -/
noncomputable def pillar (J : Set ι) [DecidablePred (· ∈ J)] (c : ι → ℝ) (ε : ℝ) (q : ι → ℝ) : ℝ := ∏ i, if i ∈ J then 1 else max (q i - c i + ε) 0 ^ 3 * max (c i + ε - q i) 0 ^ 3

omit [DecidableEq ι] in
theorem pillar_smooth (J : Set ι) [DecidablePred (· ∈ J)] (c : ι → ℝ) (ε : ℝ) : ContDiff ℝ 2 (pillar J c ε) := by
  refine contDiff_prod fun i _ => ?_
  have p : ContDiff ℝ 2 fun q : ι → ℝ => q i := contDiff_apply ℝ ℝ i
  by_cases h : i ∈ J
  · simp only [h, if_true]; exact contDiff_const
  · simp only [h, if_false]
    exact ((power 2).comp ((p.sub contDiff_const).add contDiff_const)).mul ((power 2).comp (contDiff_const.sub p))

omit [DecidableEq ι] in
theorem pillar_nonneg (J : Set ι) [DecidablePred (· ∈ J)] (c : ι → ℝ) (ε : ℝ) (q : ι → ℝ) : 0 ≤ pillar J c ε q := Finset.prod_nonneg fun i _ => by split_ifs <;> positivity

omit [DecidableEq ι] in
theorem pillar_pos (J : Set ι) [DecidablePred (· ∈ J)] {c q : ι → ℝ} {ε : ℝ} (h : ∀ i ∉ J, |q i - c i| < ε) : 0 < pillar J c ε q := by
  refine Finset.prod_pos fun i _ => ?_
  split_ifs with hi
  · exact one_pos
  · have a := abs_lt.mp (h i hi)
    exact mul_pos (pow_pos (lt_max_of_lt_left (by linarith [a.1])) _) (pow_pos (lt_max_of_lt_left (by linarith [a.2])) _)

omit [DecidableEq ι] in
theorem pillar_near (J : Set ι) [DecidablePred (· ∈ J)] {c q : ι → ℝ} {ε : ℝ} (h : pillar J c ε q ≠ 0) : ∀ i ∉ J, |q i - c i| < ε := fun i hi => by
  have := Finset.prod_ne_zero_iff.mp h i (Finset.mem_univ i)
  rw [if_neg hi] at this
  by_contra hh
  rw [not_lt, le_abs] at hh
  refine this ?_
  rcases hh with hh | hh
  · rw [max_eq_right (by linarith : c i + ε - q i ≤ 0), zero_pow (by omega), mul_zero]
  · rw [max_eq_right (by linarith : q i - c i + ε ≤ 0), zero_pow (by omega), zero_mul]

omit [DecidableEq ι] in
theorem pillar_free (J : Set ι) [DecidablePred (· ∈ J)] (c : ι → ℝ) (ε : ℝ) : Free J (pillar J c ε) := fun p q h => Finset.prod_congr rfl fun i _ => by
  by_cases hi : i ∈ J
  · simp [hi]
  · simp only [hi, if_false, h i hi]

omit [DecidableEq ι] in
/-- **Smooth parts that add up to one.** If `A` is continuous and does not depend on the variables in `J`, one is a sum of smooth functions that do not depend on them either, and `A` is nearly constant where one of them is not zero. -/
theorem pieces {Y : Type*} [NormedAddCommGroup Y] {U k : Set (ι → ℝ)} (Uo : IsOpen U) (kc : IsCompact k) (kU : k ⊆ U) {J : Set ι} {A : (ι → ℝ) → Y} (cA : ContinuousOn A U) (fr : Free J A) {ε : ℝ} (ε0 : 0 < ε) :
    ∃ (t : Finset (ι → ℝ)) (χ : (ι → ℝ) → (ι → ℝ) → ℝ), (∀ c, ContDiff ℝ 2 (χ c)) ∧ (∀ c, Free J (χ c)) ∧ (∀ c q, 0 ≤ χ c q) ∧ (∀ q ∈ k, ∑ c ∈ t, χ c q = 1) ∧ ∀ c ∈ t, ∀ q, χ c q ≠ 0 → ‖A q - A c‖ ≤ ε := by
  classical
  have near : ∀ c : ι → ℝ, ∃ r : ℝ, 0 < r ∧ (c ∈ k → ∀ q, (∀ i ∉ J, |q i - c i| < r) → ‖A q - A c‖ ≤ ε) := fun c => by
    by_cases hc : c ∈ k
    · obtain ⟨r, r0, h⟩ := Metric.continuousAt_iff.mp (cA.continuousAt (Uo.mem_nhds (kU hc))) ε ε0
      refine ⟨r, r0, fun _ q hq => ?_⟩
      have e : A q = A fun i => if i ∈ J then c i else q i := fr _ _ fun i hi => by simp [hi]
      rw [e, ← dist_eq_norm]
      refine (h ((dist_pi_lt_iff r0).mpr fun i => ?_)).le
      by_cases hi : i ∈ J
      · simp [hi, r0]
      · simpa [hi, Real.dist_eq] using hq i hi
    · exact ⟨1, one_pos, fun h => absurd h hc⟩
  choose r r0 inside using near
  obtain ⟨t, tk, cover⟩ := kc.elim_nhds_subcover (fun c => Metric.ball c (r c)) fun c _ => Metric.ball_mem_nhds c (r0 c)
  obtain ⟨S, hS⟩ : ∃ S : (ι → ℝ) → ℝ, S = fun q => ∑ c ∈ t, pillar J c (r c) q := ⟨_, rfl⟩
  have sS : ContDiff ℝ 2 S := by rw [hS]; exact ContDiff.sum fun c _ => pillar_smooth J c (r c)
  have S0 : ∀ q, 0 ≤ S q := fun q => by rw [hS]; exact Finset.sum_nonneg fun c _ => pillar_nonneg J c (r c) q
  have Sf : Free J S := fun p q h => by rw [hS]; exact Finset.sum_congr rfl fun c _ => pillar_free J c (r c) p q h
  have Sk : ∀ q ∈ k, 0 < S q := fun q hq => by
    obtain ⟨c, ct, hc⟩ := mem_iUnion₂.mp (cover hq)
    rw [hS]
    exact Finset.sum_pos' (fun c _ => pillar_nonneg J c (r c) q) ⟨c, ct, pillar_pos J fun i _ => (Real.dist_eq _ _) ▸ (dist_le_pi_dist q c i).trans_lt (Metric.mem_ball.mp hc)⟩
  obtain ⟨δ, δ0, hδ⟩ := kc.exists_forall_le' sS.continuous.continuousOn Sk
  have sR : ContDiff ℝ 2 fun q => max (δ - S q) 0 ^ 3 := (power 2).comp (contDiff_const.sub sS)
  have pos : ∀ q, 0 < S q + max (δ - S q) 0 ^ 3 := fun q => by
    rcases lt_or_ge (S q) δ with h | h
    · exact add_pos_of_nonneg_of_pos (S0 q) (pow_pos (lt_max_of_lt_left (sub_pos.mpr h)) _)
    · exact add_pos_of_pos_of_nonneg (δ0.trans_le h) (by positivity)
  refine ⟨t, fun c q => pillar J c (r c) q / (S q + max (δ - S q) 0 ^ 3), fun c => (pillar_smooth J c (r c)).div (sS.add sR) fun q => (pos q).ne', fun c p q h => ?_, fun c q => div_nonneg (pillar_nonneg J c (r c) q) (pos q).le, fun q hq => ?_, fun c ct q h => ?_⟩
  · beta_reduce
    rw [pillar_free J c (r c) p q h, Sf p q h]
  · have e : ∑ c ∈ t, pillar J c (r c) q = S q := by rw [hS]
    rw [← Finset.sum_div, e, max_eq_right (sub_nonpos.mpr (hδ q hq)), zero_pow (by omega), add_zero, div_self (Sk q hq).ne']
  · exact inside c (tk c ct) q (pillar_near J fun h' => h (by beta_reduce; rw [h', zero_div]))

/-- **A factor that does not depend on the variables of the equation goes through it.** The factor can be an operator on the content. Nothing is asked of it except that it is continuous. -/
theorem carried [CompleteSpace W] {U k : Set (ι → ℝ)} (Uo : IsOpen U) (kc : IsCompact k) (kU : k ⊆ U) {τ : ι → ℝ} {J : Set ι} (hJ : ∀ i, τ i ≠ 0 → i ∈ J) {S A : (ι → ℝ) → W →L[ℂ] W} {Ψ : (ι → ℝ) → W}
    (cΨ : ContinuousOn Ψ U) (cS : ContinuousOn S U) (cA : ContinuousOn A U) (fr : Free J A) (eq : Weakly τ S k Ψ) {f : (ι → ℝ) → ℂ} {f₁ : ι → (ι → ℝ) → ℂ} {f₂ : ι → ι → (ι → ℝ) → ℂ} (t : Test k f f₁ f₂) :
    ∫ q, twice τ f₂ q • A q (Ψ q) = ∫ q, f q • A q (S q (Ψ q)) := by
  have cSΨ := cS.clm_apply cΨ
  have cT := (twice_cont t τ).continuousOn (s := U)
  have cf := t.cont.continuousOn (s := U)
  have i1 : Integrable fun q => twice τ f₂ q • A q (Ψ q) := small Uo kc kU (cT.smul (cA.clm_apply cΨ)) fun q hq => by rw [twice_zero t τ hq, zero_smul]
  have i2 : Integrable fun q => f q • A q (S q (Ψ q)) := small Uo kc kU (cf.smul (cA.clm_apply cSΨ)) fun q hq => by rw [t.zero q hq, zero_smul]
  rw [← sub_eq_zero, ← integral_sub i1 i2, ← norm_le_zero_iff]
  have iG : Integrable fun q => ‖twice τ f₂ q • Ψ q‖ + ‖f q • S q (Ψ q)‖ :=
    (small Uo kc kU (cT.smul cΨ) fun q hq => by rw [twice_zero t τ hq, zero_smul]).norm.add (small Uo kc kU (cf.smul cSΨ) fun q hq => by rw [t.zero q hq, zero_smul]).norm
  have G0 : 0 ≤ ∫ q, (‖twice τ f₂ q • Ψ q‖ + ‖f q • S q (Ψ q)‖) := integral_nonneg fun q => by positivity
  refine le_of_forall_pos_le_add fun η η0 => ?_
  obtain ⟨C, hC⟩ : ∃ C, C = ∫ q, (‖twice τ f₂ q • Ψ q‖ + ‖f q • S q (Ψ q)‖) := ⟨_, rfl⟩
  rw [← hC] at G0
  have ε0 : 0 < η / (C + 1) := by positivity
  obtain ⟨T, χ, sχ, fχ, χ0, one, close⟩ := pieces Uo kc kU cA fr ε0
  have each : ∀ c, Integrable (fun q => (χ c q : ℂ) • A c (twice τ f₂ q • Ψ q - f q • S q (Ψ q))) ∧ ∫ q, (χ c q : ℂ) • A c (twice τ f₂ q • Ψ q - f q • S q (Ψ q)) = 0 := fun c => by
    obtain ⟨χ₁, χ₂, n⟩ := nice_of (sχ c)
    have cχ := n.cont.continuousOn (s := U)
    have tt := times t n
    have e := eq _ _ _ tt
    simp only [twice_free hJ f f₁ f₂ n (fun p q h => by rw [fχ c p q h])] at e
    have j1 : Integrable fun q => (twice τ f₂ q * (χ c q : ℂ)) • Ψ q := small Uo kc kU ((cT.mul cχ).smul cΨ) fun q hq => by rw [twice_zero t τ hq, zero_mul, zero_smul]
    have j2 : Integrable fun q => (f q * (χ c q : ℂ)) • S q (Ψ q) := small Uo kc kU ((cf.mul cχ).smul cSΨ) fun q hq => by rw [t.zero q hq, zero_mul, zero_smul]
    have s : (fun q => (χ c q : ℂ) • A c (twice τ f₂ q • Ψ q - f q • S q (Ψ q))) = fun q => A c ((twice τ f₂ q * (χ c q : ℂ)) • Ψ q - (f q * (χ c q : ℂ)) • S q (Ψ q)) := funext fun q => by
      rw [← map_smul, smul_sub, smul_smul, smul_smul, mul_comm (χ c q : ℂ), mul_comm (χ c q : ℂ)]
    have j : Integrable fun q => (twice τ f₂ q * (χ c q : ℂ)) • Ψ q - (f q * (χ c q : ℂ)) • S q (Ψ q) := j1.sub j2
    rw [s]
    refine ⟨(A c).integrable_comp j, ?_⟩
    rw [ContinuousLinearMap.integral_comp_comm _ j, integral_sub j1 j2, e, sub_self, map_zero]
  have z : ∫ q, ∑ c ∈ T, (χ c q : ℂ) • A c (twice τ f₂ q • Ψ q - f q • S q (Ψ q)) = 0 := by
    rw [integral_finset_sum _ fun c _ => (each c).1]
    exact Finset.sum_eq_zero fun c _ => (each c).2
  have i : Integrable fun q => twice τ f₂ q • A q (Ψ q) - f q • A q (S q (Ψ q)) := i1.sub i2
  rw [← sub_zero (∫ q, _), ← z, ← integral_sub i (integrable_finset_sum _ fun c _ => (each c).1), zero_add]
  refine (norm_integral_le_of_norm_le (iG.const_mul (η / (C + 1))) (Filter.Eventually.of_forall fun q => ?_)).trans ?_
  · beta_reduce
    by_cases hq : q ∈ k
    · have o : (∑ c ∈ T, (χ c q : ℂ)) = 1 := by rw [← Complex.ofReal_sum, one q hq, Complex.ofReal_one]
      have e : twice τ f₂ q • A q (Ψ q) - f q • A q (S q (Ψ q)) - ∑ c ∈ T, (χ c q : ℂ) • A c (twice τ f₂ q • Ψ q - f q • S q (Ψ q)) = ∑ c ∈ T, (χ c q : ℂ) • (A q - A c) (twice τ f₂ q • Ψ q - f q • S q (Ψ q)) := by
        simp only [ContinuousLinearMap.sub_apply, smul_sub, Finset.sum_sub_distrib, map_sub, map_smul, ← Finset.sum_smul, o, one_smul]
        abel
      rw [e]
      have b : ∀ c ∈ T, ‖(χ c q : ℂ) • (A q - A c) (twice τ f₂ q • Ψ q - f q • S q (Ψ q))‖ ≤ χ c q * (η / (C + 1) * (‖twice τ f₂ q • Ψ q‖ + ‖f q • S q (Ψ q)‖)) := fun c ct => by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (χ0 c q)]
        by_cases h : χ c q = 0
        · rw [h, zero_mul, zero_mul]
        · exact mul_le_mul_of_nonneg_left (((A q - A c).le_opNorm _).trans (mul_le_mul (close c ct q h) (norm_sub_le _ _) (norm_nonneg _) ε0.le)) (χ0 c q)
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum b).trans ?_)
      rw [← Finset.sum_mul, one q hq, one_mul]
    · simp [twice_zero t τ hq, t.zero q hq]
  · rw [integral_const_mul, ← hC, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith

/-! ### Part C. What the two equations say together -/

/-- Both equations, used one after the other. The equation with `σ` has on its other side `A + r P`. Here `A` and `r` do not depend on the variables of the equation with `τ`, and `P` has two slopes. -/
theorem half [CompleteSpace W] {U k : Set (ι → ℝ)} (Uo : IsOpen U) (kc : IsCompact k) (kU : k ⊆ U) {σ τ : ι → ℝ} {J : Set ι} (hJ : ∀ i, τ i ≠ 0 → i ∈ J) {S A : (ι → ℝ) → W →L[ℂ] W} {r P : (ι → ℝ) → ℂ} {P₁ : ι → (ι → ℝ) → ℂ} {P₂ : ι → ι → (ι → ℝ) → ℂ} {Ψ : (ι → ℝ) → W}
    (cΨ : ContinuousOn Ψ U) (cS : ContinuousOn S U) (cA : ContinuousOn A U) (cr : ContinuousOn r U) (fA : Free J A) (fr : Free J r) (nP : Nice P P₁ P₂)
    (hσ : Weakly σ (fun q => A q + (r q * P q) • ContinuousLinearMap.id ℂ W) k Ψ) (hτ : Weakly τ S k Ψ)
    {g : (ι → ℝ) → ℂ} {g₁ T₁ : ι → (ι → ℝ) → ℂ} {g₂ T₂ : ι → ι → (ι → ℝ) → ℂ} (t : Test k g g₁ g₂) (t' : Test k (twice τ g₂) T₁ T₂) :
    Integrable (fun q => (r q * (g q * twice τ P₂ q + 2 * both τ g₁ P₁ q)) • Ψ q) ∧
    ∫ q, twice σ T₂ q • Ψ q = (∫ q, g q • (A q + (r q * P q) • ContinuousLinearMap.id ℂ W) (S q (Ψ q))) - ∫ q, (r q * (g q * twice τ P₂ q + 2 * both τ g₁ P₁ q)) • Ψ q := by
  have cSΨ := cS.clm_apply cΨ
  have cg := t.cont.continuousOn (s := U)
  have cT := (twice_cont t τ).continuousOn (s := U)
  have cP := nP.cont.continuousOn (s := U)
  have cX : ContinuousOn (fun q => g q * twice τ P₂ q + 2 * both τ g₁ P₁ q) U := by
    have c1 : Continuous (twice τ P₂) := continuous_finset_sum _ fun i _ => continuous_const.mul (nP.cont₂ i i)
    have c2 : Continuous (both τ g₁ P₁) := continuous_finset_sum _ fun i _ => continuous_const.mul ((t.cont₁ i).mul (nP.cont₁ i))
    exact ((t.cont.mul c1).add (continuous_const.mul c2)).continuousOn
  have zX : ∀ q ∉ k, g q * twice τ P₂ q + 2 * both τ g₁ P₁ q = 0 := fun q hq => by
    have : both τ g₁ P₁ q = 0 := Finset.sum_eq_zero fun i _ => by rw [t.zero₁ i q hq, zero_mul, mul_zero]
    rw [t.zero q hq, this, zero_mul, mul_zero, add_zero]
  have iX : Integrable (fun q => (r q * (g q * twice τ P₂ q + 2 * both τ g₁ P₁ q)) • Ψ q) := small Uo kc kU ((cr.mul cX).smul cΨ) fun q hq => by rw [zX q hq, mul_zero, zero_smul]
  have i1 : Integrable fun q => twice τ g₂ q • A q (Ψ q) := small Uo kc kU (cT.smul (cA.clm_apply cΨ)) fun q hq => by rw [twice_zero t τ hq, zero_smul]
  have i2 : Integrable fun q => (twice τ g₂ q * P q + (2 * both τ g₁ P₁ q + g q * twice τ P₂ q)) • (r q • ContinuousLinearMap.id ℂ W) (Ψ q) :=
    small Uo kc kU (((cT.mul cP).add (cX.congr fun q _ => add_comm _ _)).smul ((cr.smul continuousOn_const).clm_apply cΨ)) fun q hq => by rw [twice_zero t τ hq, add_comm (2 * _), zX q hq, zero_mul, add_zero, zero_smul]
  have j1 : Integrable fun q => g q • A q (S q (Ψ q)) := small Uo kc kU (cg.smul (cA.clm_apply cSΨ)) fun q hq => by rw [t.zero q hq, zero_smul]
  have j2 : Integrable fun q => (g q * P q) • (r q • ContinuousLinearMap.id ℂ W) (S q (Ψ q)) := small Uo kc kU ((cg.mul cP).smul ((cr.smul continuousOn_const).clm_apply cSΨ)) fun q hq => by rw [t.zero q hq, zero_mul, zero_smul]
  have e1 := carried Uo kc kU hJ cΨ cS cA fA hτ t
  have e2 := carried Uo kc kU hJ cΨ cS (A := fun q => r q • ContinuousLinearMap.id ℂ W) (cr.smul continuousOn_const) (fun p q h => by beta_reduce; rw [fr p q h]) hτ (times t nP)
  simp only [twice_times] at e2
  refine ⟨iX, ?_⟩
  rw [hσ _ _ _ t']
  have i12 : Integrable fun q => twice τ g₂ q • A q (Ψ q) + (twice τ g₂ q * P q + (2 * both τ g₁ P₁ q + g q * twice τ P₂ q)) • (r q • ContinuousLinearMap.id ℂ W) (Ψ q) := i1.add i2
  have a : ∫ q, twice τ g₂ q • (A q + (r q * P q) • ContinuousLinearMap.id ℂ W) (Ψ q) = (∫ q, twice τ g₂ q • A q (Ψ q)) + (∫ q, (twice τ g₂ q * P q + (2 * both τ g₁ P₁ q + g q * twice τ P₂ q)) • (r q • ContinuousLinearMap.id ℂ W) (Ψ q))
      - ∫ q, (r q * (g q * twice τ P₂ q + 2 * both τ g₁ P₁ q)) • Ψ q := by
    rw [← integral_add i1 i2, ← integral_sub i12 iX]
    refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply]
    module
  have b : ∫ q, g q • (A q + (r q * P q) • ContinuousLinearMap.id ℂ W) (S q (Ψ q)) = (∫ q, g q • A q (S q (Ψ q))) + ∫ q, (g q * P q) • (r q • ContinuousLinearMap.id ℂ W) (S q (Ψ q)) := by
    rw [← integral_add j1 j2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply]
    module
  rw [a, b, e1, e2]

/-- **What two equations say together.** Let `Ψ` be continuous and obey two equations in the weak form,

`∑ σ ∂∂ Ψ = (A + r P) Ψ` and `∑ τ ∂∂ Ψ = (B + s Q) Ψ`.

`A` and `r` do not depend on the variables of the second equation, `B` and `s` not on those of the first, and the two right sides commute. Then the terms with four slopes and those with the products of the right sides drop out, and an equation with one slope is left. -/
theorem left_over [CompleteSpace W] {U k : Set (ι → ℝ)} (Uo : IsOpen U) (kc : IsCompact k) (kU : k ⊆ U) {σ τ : ι → ℝ} {I J : Set ι} (hI : ∀ i, σ i ≠ 0 → i ∈ I) (hJ : ∀ i, τ i ≠ 0 → i ∈ J) {A B : (ι → ℝ) → W →L[ℂ] W} {r s P Q : (ι → ℝ) → ℂ}
    {P₁ Q₁ : ι → (ι → ℝ) → ℂ} {P₂ Q₂ : ι → ι → (ι → ℝ) → ℂ} {Ψ : (ι → ℝ) → W} (cΨ : ContinuousOn Ψ U) (cA : ContinuousOn A U) (cB : ContinuousOn B U) (cr : ContinuousOn r U) (cs : ContinuousOn s U)
    (fA : Free J A) (fr : Free J r) (fB : Free I B) (fs : Free I s) (nP : Nice P P₁ P₂) (nQ : Nice Q Q₁ Q₂) (comm : ∀ q ∈ U, ∀ v, A q (B q v) = B q (A q v))
    (hσ : Weakly σ (fun q => A q + (r q * P q) • ContinuousLinearMap.id ℂ W) k Ψ) (hτ : Weakly τ (fun q => B q + (s q * Q q) • ContinuousLinearMap.id ℂ W) k Ψ)
    {g : (ι → ℝ) → ℂ} {g₁ S₁ T₁ : ι → (ι → ℝ) → ℂ} {g₂ S₂ T₂ : ι → ι → (ι → ℝ) → ℂ} (t : Test k g g₁ g₂) (tτ : Test k (twice τ g₂) T₁ T₂) (tσ : Test k (twice σ g₂) S₁ S₂) (same : ∀ q, twice σ T₂ q = twice τ S₂ q) :
    ∫ q, ((r q * (g q * twice τ P₂ q + 2 * both τ g₁ P₁ q)) - (s q * (g q * twice σ Q₂ q + 2 * both σ g₁ Q₁ q))) • Ψ q = 0 := by
  have cS : ContinuousOn (fun q => A q + (r q * P q) • ContinuousLinearMap.id ℂ W) U := cA.add ((cr.mul nP.cont.continuousOn).smul continuousOn_const)
  have cT : ContinuousOn (fun q => B q + (s q * Q q) • ContinuousLinearMap.id ℂ W) U := cB.add ((cs.mul nQ.cont.continuousOn).smul continuousOn_const)
  obtain ⟨i1, e1⟩ := half Uo kc kU hJ cΨ cT cA cr fA fr nP hσ hτ t tτ
  obtain ⟨i2, e2⟩ := half Uo kc kU hI cΨ cS cB cs fB fs nQ hτ hσ t tσ
  have c : ∫ q, g q • (A q + (r q * P q) • ContinuousLinearMap.id ℂ W) ((B q + (s q * Q q) • ContinuousLinearMap.id ℂ W) (Ψ q)) = ∫ q, g q • (B q + (s q * Q q) • ContinuousLinearMap.id ℂ W) ((A q + (r q * P q) • ContinuousLinearMap.id ℂ W) (Ψ q)) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
    by_cases hq : q ∈ k
    · simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, map_add, map_smul, comm q (kU hq)]
      module
    · simp only [t.zero q hq, zero_smul]
  simp only [same] at e1
  rw [e1, c] at e2
  have := sub_right_injective e2
  simp only [sub_smul]
  rw [integral_sub i1 i2, this, sub_self]

/-! ### Part D. Products of functions of one variable -/

/-- A function of one variable with `n` orders that is zero outside the set `I`. -/
structure Tame (n : ℕ) (I : Set ℝ) (b : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ n b
  zero : ∀ u ∉ I, b u = 0

theorem Tame.next {n : ℕ} {I : Set ℝ} (Ic : IsClosed I) {b : ℝ → ℝ} (t : Tame (n + 1) I b) : Tame n I (deriv b) where
  smooth := by
    have := t.smooth
    push_cast at this
    exact (contDiff_succ_iff_deriv.mp this).2.2
  zero u hu := by
    have : b =ᶠ[𝓝 u] fun _ => 0 := Filter.eventuallyEq_of_mem (Ic.isOpen_compl.mem_nhds hu) fun v hv => t.zero v hv
    rw [this.deriv_eq, deriv_const]

theorem Tame.less {n m : ℕ} (h : m ≤ n) {I : Set ℝ} {b : ℝ → ℝ} (t : Tame n I b) : Tame m I b := ⟨t.smooth.of_le (by exact_mod_cast h), t.zero⟩

/-- The product of functions of one variable each. -/
noncomputable def mult (B : ι → ℝ → ℝ) (q : ι → ℝ) : ℂ := ((∏ i, B i (q i) : ℝ) : ℂ)

/-- The factor `i` is replaced by its slope. -/
noncomputable def step (B : ι → ℝ → ℝ) (i : ι) : ι → ℝ → ℝ := update B i (deriv (B i))

omit [Fintype ι] in
theorem step_tame {n : ℕ} {I : ι → Set ℝ} (Ic : ∀ i, IsClosed (I i)) {B : ι → ℝ → ℝ} (t : ∀ i, Tame (n + 1) (I i) (B i)) (i : ι) : ∀ j, Tame n (I j) (step B i j) := fun j => by
  by_cases h : j = i
  · subst h; rw [step, update_self]; exact (t j).next (Ic j)
  · rw [step, update_of_ne h]; exact (t j).less (by omega)

omit [Fintype ι] in
theorem step_comm (B : ι → ℝ → ℝ) (i j : ι) : step (step (step (step B j) j) i) i = step (step (step (step B i) i) j) j := by
  by_cases h : i = j
  · rw [h]
  · simp only [step, update_self, update_of_ne h, update_of_ne (Ne.symm h), update_idem]
    rw [update_comm h]

omit [DecidableEq ι] in
theorem mult_cont {B : ι → ℝ → ℝ} (c : ∀ i, Continuous (B i)) : Continuous (mult B) :=
  Complex.continuous_ofReal.comp (continuous_finset_prod _ fun i _ => (c i).comp (continuous_apply i))

theorem mult_slope {B : ι → ℝ → ℝ} (d : ∀ i, Differentiable ℝ (B i)) (i : ι) : Slope (along i) (mult B) (mult (step B i)) := fun q => by
  have e : (fun t : ℝ => mult B (q + t • along i)) = fun t : ℝ => ((B i (q i + t) * ∏ j ∈ Finset.univ.erase i, B j (q j) : ℝ) : ℂ) := funext fun t => by
    rw [mult, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    congr 2
    · simp [along_self]
    · exact Finset.prod_congr rfl fun j hj => by simp [along_other (Finset.ne_of_mem_erase hj)]
  have e' : mult (step B i) q = ((deriv (B i) (q i) * ∏ j ∈ Finset.univ.erase i, B j (q j) : ℝ) : ℂ) := by
    rw [mult, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), step, update_self]
    congr 2
    exact Finset.prod_congr rfl fun j hj => by rw [update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [e, e']
  have h : HasDerivAt (fun t : ℝ => B i (q i + t)) (deriv (B i) (q i)) 0 := by
    have := (d i (q i + 0)).hasDerivAt.comp_const_add (q i) 0
    rwa [add_zero] at this
  exact (h.mul_const _).ofReal_comp

omit [DecidableEq ι] in
theorem mult_zero {n : ℕ} {I : ι → Set ℝ} {B : ι → ℝ → ℝ} (t : ∀ i, Tame n (I i) (B i)) {q : ι → ℝ} (hq : q ∉ univ.pi I) : mult B q = 0 := by
  simp only [mem_pi, mem_univ, true_implies, not_forall] at hq
  obtain ⟨i, hi⟩ := hq
  rw [mult, Finset.prod_eq_zero (Finset.mem_univ i) ((t i).zero _ hi), Complex.ofReal_zero]

/-- A product of functions of one variable is a test function. -/
theorem mult_test {I : ι → Set ℝ} (Ic : ∀ i, IsClosed (I i)) {B : ι → ℝ → ℝ} (t : ∀ i, Tame 2 (I i) (B i)) : Test (univ.pi I) (mult B) (fun i => mult (step B i)) fun i j => mult (step (step B i) j) := by
  have t1 := fun i => step_tame (n := 1) Ic t i
  have t2 := fun i j => step_tame (n := 0) Ic (t1 i) j
  have d : ∀ {B : ι → ℝ → ℝ}, (∀ i, Tame 1 (I i) (B i)) → ∀ i, Differentiable ℝ (B i) := fun t i => (t i).smooth.differentiable (by norm_num)
  have c : ∀ {n : ℕ} {B : ι → ℝ → ℝ}, (∀ i, Tame n (I i) (B i)) → Continuous (mult B) := fun t => mult_cont fun i => (t i).smooth.continuous
  exact ⟨c t, fun i => c (t1 i), fun i j => c (t2 i j), fun q hq => mult_zero t hq, fun i q hq => mult_zero (t1 i) hq, fun i j q hq => mult_zero (t2 i j) hq,
    fun i => mult_slope (d fun i => (t i).less one_le_two) i, fun i j => mult_slope (d (t1 i)) j⟩

omit [Fintype ι] in
/-- A sum of test functions is a test function. -/
theorem sum_test {k : Set (ι → ℝ)} {α : Type*} (s : Finset α) (c : α → ℂ) {f : α → (ι → ℝ) → ℂ} {f₁ : α → ι → (ι → ℝ) → ℂ} {f₂ : α → ι → ι → (ι → ℝ) → ℂ} (t : ∀ a, Test k (f a) (f₁ a) (f₂ a)) :
    Test k (fun q => ∑ a ∈ s, c a * f a q) (fun i q => ∑ a ∈ s, c a * f₁ a i q) fun i j q => ∑ a ∈ s, c a * f₂ a i j q where
  cont := continuous_finset_sum _ fun a _ => continuous_const.mul (t a).cont
  cont₁ i := continuous_finset_sum _ fun a _ => continuous_const.mul ((t a).cont₁ i)
  cont₂ i j := continuous_finset_sum _ fun a _ => continuous_const.mul ((t a).cont₂ i j)
  zero q hq := Finset.sum_eq_zero fun a _ => by rw [(t a).zero q hq, mul_zero]
  zero₁ i q hq := Finset.sum_eq_zero fun a _ => by rw [(t a).zero₁ i q hq, mul_zero]
  zero₂ i j q hq := Finset.sum_eq_zero fun a _ => by rw [(t a).zero₂ i j q hq, mul_zero]
  slope i q := HasDerivAt.fun_sum fun a _ => ((t a).slope i q).const_mul (c a)
  slope₁ i j q := HasDerivAt.fun_sum fun a _ => ((t a).slope₁ i j q).const_mul (c a)

/-- **What two equations say together, for products of functions of one variable.** -/
theorem left_mult [CompleteSpace W] {U : Set (ι → ℝ)} (Uo : IsOpen U) {I' : ι → Set ℝ} (Ic : ∀ i, IsCompact (I' i)) (kU : univ.pi I' ⊆ U) {σ τ : ι → ℝ} {I J : Set ι} (hI : ∀ i, σ i ≠ 0 → i ∈ I) (hJ : ∀ i, τ i ≠ 0 → i ∈ J) {A B : (ι → ℝ) → W →L[ℂ] W} {r s P Q : (ι → ℝ) → ℂ}
    {P₁ Q₁ : ι → (ι → ℝ) → ℂ} {P₂ Q₂ : ι → ι → (ι → ℝ) → ℂ} {Ψ : (ι → ℝ) → W} (cΨ : ContinuousOn Ψ U) (cA : ContinuousOn A U) (cB : ContinuousOn B U) (cr : ContinuousOn r U) (cs : ContinuousOn s U)
    (fA : Free J A) (fr : Free J r) (fB : Free I B) (fs : Free I s) (nP : Nice P P₁ P₂) (nQ : Nice Q Q₁ Q₂) (comm : ∀ q ∈ U, ∀ v, A q (B q v) = B q (A q v))
    (hσ : Weakly σ (fun q => A q + (r q * P q) • ContinuousLinearMap.id ℂ W) (univ.pi I') Ψ) (hτ : Weakly τ (fun q => B q + (s q * Q q) • ContinuousLinearMap.id ℂ W) (univ.pi I') Ψ)
    {b : ι → ℝ → ℝ} (t : ∀ i, Tame 4 (I' i) (b i)) :
    ∫ q, ((r q * (mult b q * twice τ P₂ q + 2 * both τ (fun i => mult (step b i)) P₁ q)) - (s q * (mult b q * twice σ Q₂ q + 2 * both σ (fun i => mult (step b i)) Q₁ q))) • Ψ q = 0 := by
  have Id := fun i => (Ic i).isClosed
  have t2 : ∀ i j, Tame 2 (I' j) (step (step b i) i j) := fun i => step_tame (n := 2) Id (step_tame (n := 3) Id t i) i
  have T := mult_test Id fun i => (t i).less (by omega : 2 ≤ 4)
  have s2 := fun ρ : ι → ℝ => sum_test Finset.univ (fun i => (ρ i : ℂ)) fun i => mult_test Id (t2 i)
  refine left_over Uo (isCompact_univ_pi Ic) kU hI hJ cΨ cA cB cr cs fA fr fB fs nP nQ comm hσ hτ T (s2 τ) (s2 σ) fun q => ?_
  simp only [twice, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [step_comm b j i]
  ring

/-! ### Part E. From the weak equation with one slope to lines -/

/-- **The equation with one slope that is left, in the weak form.** `u` and `v` are the two variables of the field. -/
def Left (u v : ι) (r s : (ι → ℝ) → ℝ) (k : Set (ι → ℝ)) (Ψ : (ι → ℝ) → W) : Prop :=
  ∀ I : ι → Set ℝ, (∀ i, IsCompact (I i)) → univ.pi I ⊆ k → ∀ b : ι → ℝ → ℝ, (∀ i, Tame 4 (I i) (b i)) →
    ∫ q, (((s q - r q : ℝ) : ℂ) * mult b q + 2 * ((q u - q v : ℝ) : ℂ) * ((s q : ℂ) * mult (step b u) q + (r q : ℂ) * mult (step b v) q)) • Ψ q = 0

/-- A function of one number that is positive between `-1` and `1`. -/
noncomputable def bell (x : ℝ) : ℝ := max (1 - x ^ 2) 0 ^ 5

theorem bell_tame : Tame 4 (Icc (-1) 1) bell where
  smooth := (power 4).comp (contDiff_const.sub (contDiff_id.pow 2))
  zero x hx := by
    have : 1 - x ^ 2 ≤ 0 := by
      by_contra h
      exact hx (abs_le.mp (abs_le_one_iff_mul_self_le_one.mpr (by nlinarith)))
    rw [bell, max_eq_right this, zero_pow (by omega)]

/-- The product of these functions. -/
noncomputable def bells : ι → ℝ → ℝ := fun _ => bell

/-- The bounded set outside which the product is zero. -/
def room : Set (ι → ℝ) := univ.pi fun _ => Icc (-1) 1

omit [DecidableEq ι] [Fintype ι] in
theorem room_compact : IsCompact (room : Set (ι → ℝ)) := isCompact_univ_pi fun _ => isCompact_Icc

theorem bells_test : Test (room : Set (ι → ℝ)) (mult bells) (fun i => mult (step bells i)) fun i j => mult (step (step bells i) j) :=
  mult_test (fun _ => isClosed_Icc) fun _ => bell_tame.less (by omega)

/-- The sum of the product is a positive number. -/
theorem bells_pos : ∃ N : ℝ, 0 < N ∧ ∫ q : ι → ℝ, mult bells q = (N : ℂ) := by
  have c : Continuous fun q : ι → ℝ => ∏ i, bell (q i) := continuous_finset_prod _ fun i _ => bell_tame.smooth.continuous.comp (continuous_apply i)
  refine ⟨∫ q : ι → ℝ, ∏ i, bell (q i), ?_, integral_ofReal⟩
  refine c.integral_pos_of_hasCompactSupport_nonneg_nonzero (HasCompactSupport.intro (room_compact (ι := ι)) fun q hq => ?_) (fun q => Finset.prod_nonneg fun i _ => by unfold bell; positivity) (x := 0) ?_
  · have := (bells_test (ι := ι)).zero q hq
    rw [mult, Complex.ofReal_eq_zero] at this
    exact this
  · simp [bell]

/-- The point `c` moved by `z`, with the factor `η` in the two directions of the field and `ε` in the others. -/
def near (u v : ι) (c : ι → ℝ) (η ε : ℝ) (z : ι → ℝ) : ι → ℝ := fun i => c i + (if i = u ∨ i = v then η else ε) * z i

omit [Fintype ι] in
theorem near_cont (u v : ι) : Continuous fun x : (ι → ℝ) × ℝ × ℝ × (ι → ℝ) => near u v x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  refine continuous_pi fun i => ?_
  unfold near
  by_cases h : i = u ∨ i = v
  · simp only [h, if_true]; fun_prop
  · simp only [h, if_false]; fun_prop

/-- A change of the variables. -/
theorem scaled (u v : ι) (c : ι → ℝ) {η ε : ℝ} (η0 : 0 < η) (ε0 : 0 < ε) {F : (ι → ℝ) → W} (cF : Continuous F) (z : ∫ q, F q = 0) : ∫ x, F (near u v c η ε x) = 0 := by
  obtain ⟨D, hD⟩ : ∃ D : ι → ℝ, D = fun i => if i = u ∨ i = v then η else ε := ⟨_, rfl⟩
  have D0 : ∀ i, D i ≠ 0 := fun i => by rw [hD]; beta_reduce; split_ifs; exacts [η0.ne', ε0.ne']
  have det : LinearMap.det (Matrix.toLin' (Matrix.diagonal D)) ≠ 0 := by
    rw [LinearMap.det_toLin', Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => D0 i
  have m := Real.map_linearMap_volume_pi_eq_smul_volume_pi det
  have cf : Continuous (Matrix.toLin' (Matrix.diagonal D)) := LinearMap.continuous_on_pi _
  have e : ∀ x, near u v c η ε x = c + Matrix.toLin' (Matrix.diagonal D) x := fun x => funext fun i => by
    rw [Pi.add_apply, Matrix.toLin'_apply, Matrix.mulVec_diagonal, hD, near]
  have cF' : Continuous fun y => F (c + y) := by fun_prop
  simp only [e]
  rw [← integral_map (φ := Matrix.toLin' (Matrix.diagonal D)) cf.measurable.aemeasurable (f := fun y => F (c + y)) cF'.aestronglyMeasurable, m, integral_smul_measure, integral_add_left_eq_self, z, smul_zero]

omit [InnerProductSpace ℂ W] in
/-- A continuous function that is zero close to zero on one side is zero at zero. -/
theorem zero_limit {H : ℝ → W} (c : Continuous H) {ρ : ℝ} (ρ0 : 0 < ρ) (z : ∀ ε, 0 < ε → ε ≤ ρ → H ε = 0) : H 0 = 0 := by
  have s : closure (Ioc 0 ρ) ⊆ H ⁻¹' {0} := closure_minimal (fun ε hε => z ε hε.1 hε.2) (isClosed_singleton.preimage c)
  rw [closure_Ioc ρ0.ne] at s
  exact s (left_mem_Icc.mpr ρ0.le)

omit [DecidableEq ι] [InnerProductSpace ℂ W] in
/-- A sum over a bounded set depends continuously on a parameter. -/
theorem sum_cont {Y : Type*} [TopologicalSpace Y] [NormedSpace ℝ W] {f : Y → (ι → ℝ) → W} {k : Set (ι → ℝ)} (kc : IsCompact k) (c : Continuous (uncurry f)) (z : ∀ y, ∀ x ∉ k, f y x = 0) : Continuous fun y => ∫ x, f y x :=
  continuousOn_univ.mp (continuousOn_integral_of_compact_support kc c.continuousOn fun y x _ hx => z y x hx)

/-- The product of the functions `bell`, moved to `c` and made narrow. -/
noncomputable def small_bells (u v : ι) (c : ι → ℝ) (η ε : ℝ) : ι → ℝ → ℝ := fun i x => bell ((if i = u ∨ i = v then η else ε)⁻¹ * (x - c i))

omit [Fintype ι] in
theorem small_tame (u v : ι) (c : ι → ℝ) {η ε : ℝ} (η0 : 0 < η) (ε0 : 0 < ε) (i : ι) : Tame 4 (Icc (c i - if i = u ∨ i = v then η else ε) (c i + if i = u ∨ i = v then η else ε)) (small_bells u v c η ε i) := by
  obtain ⟨d, hd⟩ : ∃ d, d = if i = u ∨ i = v then η else ε := ⟨_, rfl⟩
  have d0 : 0 < d := by rw [hd]; split_ifs <;> assumption
  have e : small_bells u v c η ε i = fun x => bell (d⁻¹ * (x - c i)) := by rw [hd]; rfl
  rw [e, ← hd]
  refine ⟨bell_tame.smooth.comp (contDiff_const.mul (contDiff_id.sub contDiff_const)), fun x hx => bell_tame.zero _ fun h => hx ?_⟩
  have a : d⁻¹ * (x - c i) = (x - c i) / d := by rw [div_eq_inv_mul]
  rw [a] at h
  have h1 := (le_div_iff₀ d0).mp h.1
  have h2 := (div_le_iff₀ d0).mp h.2
  constructor <;> linarith

theorem small_at (u v : ι) (c : ι → ℝ) {η ε : ℝ} (η0 : 0 < η) (ε0 : 0 < ε) (x : ι → ℝ) : mult (small_bells u v c η ε) (near u v c η ε x) = mult bells x := by
  unfold mult
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  have d0 : (if i = u ∨ i = v then η else ε) ≠ 0 := by split_ifs; exacts [η0.ne', ε0.ne']
  simp only [small_bells, near, bells, add_sub_cancel_left, inv_mul_cancel_left₀ d0]

theorem small_step (u v : ι) (c : ι → ℝ) {η ε : ℝ} (η0 : 0 < η) (ε0 : 0 < ε) (x : ι → ℝ) {j : ι} (hj : j = u ∨ j = v) : mult (step (small_bells u v c η ε) j) (near u v c η ε x) = (η : ℂ)⁻¹ * mult (step bells j) x := by
  unfold mult
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), ← Finset.mul_prod_erase Finset.univ (fun i => step bells j i (x i)) (Finset.mem_univ j), ← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_assoc]
  congr 2
  · simp only [step, update_self]
    have e : small_bells u v c η ε j = fun x => bell (η⁻¹ * (x - c j)) := by funext x; simp only [small_bells, hj, if_true]
    have h : HasDerivAt (fun x => bell (η⁻¹ * (x - c j))) (deriv bell (η⁻¹ * (near u v c η ε x j - c j)) * (η⁻¹ * 1)) (near u v c η ε x j) :=
      ((bell_tame.smooth.differentiable (by norm_num)) _).hasDerivAt.comp _ (((hasDerivAt_id _).sub_const _).const_mul _)
    rw [e, h.deriv]
    simp only [near, hj, if_true, add_sub_cancel_left, inv_mul_cancel_left₀ η0.ne', bells]
    ring
  · refine Finset.prod_congr rfl fun i hi => ?_
    have d0 : (if i = u ∨ i = v then η else ε) ≠ 0 := by split_ifs; exacts [η0.ne', ε0.ne']
    rw [step, step, update_of_ne (Finset.ne_of_mem_erase hi), update_of_ne (Finset.ne_of_mem_erase hi)]
    simp only [small_bells, near, bells, add_sub_cancel_left, inv_mul_cancel_left₀ d0]

/-- **The equation with one slope, looked at with a function that is narrow in all variables but the two fields.** The limit is an equation in these two variables only. -/
theorem plane {u v : ι} {r s : (ι → ℝ) → ℝ} {k : Set (ι → ℝ)} {Ψ : (ι → ℝ) → W} (cr : Continuous r) (cs : Continuous s) (cΨ : Continuous Ψ) (w : Left u v r s k Ψ) (c : ι → ℝ) {η : ℝ} (η0 : 0 < η) (inside : Metric.closedBall c η ⊆ k) :
    ∫ x, (((s (near u v c η 0 x) - r (near u v c η 0 x) : ℝ) : ℂ) * mult bells x + 2 * ((near u v c η 0 x u - near u v c η 0 x v : ℝ) : ℂ) * ((s (near u v c η 0 x) : ℂ) * ((η : ℂ)⁻¹ * mult (step bells u) x) + (r (near u v c η 0 x) : ℂ) * ((η : ℂ)⁻¹ * mult (step bells v) x))) • Ψ (near u v c η 0 x) = 0 := by
  have t := bells_test (ι := ι)
  have cn : Continuous fun p : ℝ × (ι → ℝ) => near u v c η p.1 p.2 := (near_cont u v).comp (f := fun p : ℝ × (ι → ℝ) => (c, η, p.1, p.2)) (by fun_prop)
  have c0 := t.cont
  have c1 := t.cont₁ u
  have c2 := t.cont₁ v
  have cu : Continuous fun p : ℝ × (ι → ℝ) => near u v c η p.1 p.2 u := (continuous_apply u).comp cn
  have cv : Continuous fun p : ℝ × (ι → ℝ) => near u v c η p.1 p.2 v := (continuous_apply v).comp cn
  refine zero_limit (H := fun ε => ∫ x, (((s (near u v c η ε x) - r (near u v c η ε x) : ℝ) : ℂ) * mult bells x + 2 * ((near u v c η ε x u - near u v c η ε x v : ℝ) : ℂ) * ((s (near u v c η ε x) : ℂ) * ((η : ℂ)⁻¹ * mult (step bells u) x) + (r (near u v c η ε x) : ℂ) * ((η : ℂ)⁻¹ * mult (step bells v) x))) • Ψ (near u v c η ε x))
    (sum_cont room_compact ?_ fun ε x hx => ?_) η0 fun ε ε0 εη => ?_
  · unfold uncurry
    have cs' := cs.comp cn
    have cr' := cr.comp cn
    have cΨ' := cΨ.comp cn
    simp only [comp_def] at cs' cr' cΨ'
    refine Continuous.smul (((Complex.continuous_ofReal.comp (cs'.sub cr')).mul (c0.comp continuous_snd)).add ((continuous_const.mul (Complex.continuous_ofReal.comp (cu.sub cv))).mul (((Complex.continuous_ofReal.comp cs').mul (continuous_const.mul (c1.comp continuous_snd))).add
      ((Complex.continuous_ofReal.comp cr').mul (continuous_const.mul (c2.comp continuous_snd)))))) cΨ'
  · rw [t.zero x hx, t.zero₁ u x hx, t.zero₁ v x hx]; simp
  · have T := small_tame u v c η0 ε0
    have sub : (univ.pi fun i => Icc (c i - if i = u ∨ i = v then η else ε) (c i + if i = u ∨ i = v then η else ε)) ⊆ k := fun q hq => inside (by
      rw [Metric.mem_closedBall, dist_pi_le_iff η0.le]
      intro i
      have := hq i (mem_univ i)
      have le : (if i = u ∨ i = v then η else ε) ≤ η := by split_ifs; exacts [le_rfl, εη]
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith [this.1, this.2])
    have W0 := w _ (fun i => isCompact_Icc) sub _ T
    have tt := mult_test (fun i => isClosed_Icc) fun i => (T i).less (by omega : 2 ≤ 4)
    have d0 := tt.cont
    have d1 := tt.cont₁ u
    have d2 := tt.cont₁ v
    have := scaled u v c η0 ε0 (F := fun q => (((s q - r q : ℝ) : ℂ) * mult (small_bells u v c η ε) q + 2 * ((q u - q v : ℝ) : ℂ) * ((s q : ℂ) * mult (step (small_bells u v c η ε) u) q + (r q : ℂ) * mult (step (small_bells u v c η ε) v) q)) • Ψ q) (by fun_prop) W0
    simpa only [small_at u v c η0 ε0, small_step u v c η0 ε0 _ (Or.inl rfl : u = u ∨ u = v), small_step u v c η0 ε0 _ (Or.inr rfl : v = u ∨ v = v)] using this

omit [Fintype ι] in
theorem near_shift (u v : ι) (p : ι → ℝ) {η : ℝ} (η0 : η ≠ 0) (a b τ : ℝ) (x : ι → ℝ) :
    near u v p η 0 (x + τ • (η⁻¹ • (a • along u + b • along v))) = near u v (p + τ • (a • along u + b • along v)) η 0 x := funext fun i => by
  by_cases h : i = u ∨ i = v
  · simp only [near, h, if_true, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  · have h1 : i ≠ u := fun e => h (Or.inl e)
    have h2 : i ≠ v := fun e => h (Or.inr e)
    simp [near, h, along_other h1, along_other h2]

/-- The slope of the product of the functions `bell` in a slanted direction. -/
theorem bells_slant (u v : ι) (a b : ℝ) : Slope (a • along u + b • along v) (mult (bells (ι := ι))) fun q => (a : ℂ) * mult (step bells u) q + (b : ℂ) * mult (step bells v) q := fun q => by
  have sm : ContDiff ℝ 1 fun q : ι → ℝ => ∏ i, bells i (q i) := contDiff_prod fun i _ => (bell_tame.less (by omega : 1 ≤ 4)).smooth.comp (contDiff_apply ℝ ℝ i)
  have d : DifferentiableAt ℝ (mult (bells (ι := ι))) q := (Complex.ofRealCLM.differentiableAt).comp q (sm.differentiable le_rfl q)
  obtain ⟨L, hL⟩ : ∃ L, L = fderiv ℝ (mult (bells (ι := ι))) q := ⟨_, rfl⟩
  have h : HasFDerivAt (mult (bells (ι := ι))) L q := hL ▸ d.hasFDerivAt
  have go : ∀ e : ι → ℝ, HasDerivAt (fun t : ℝ => mult bells (q + t • e)) (L e) 0 := fun e => by
    have l : HasDerivAt (fun t : ℝ => q + t • e) e 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add q
    have h' : HasFDerivAt (mult (bells (ι := ι))) L (q + (0 : ℝ) • e) := by rwa [zero_smul, add_zero]
    exact h'.comp_hasDerivAt 0 l
  have e1 : ∀ i, L (along i) = mult (step bells i) q := fun i => (go (along i)).unique ((bells_test (ι := ι)).slope i q)
  have := go (a • along u + b • along v)
  rw [map_add, map_smul, map_smul, e1, e1, Complex.real_smul, Complex.real_smul] at this
  exact this

/-- The state times twice the difference of the fields. -/
noncomputable def lever (u v : ι) (Ψ : (ι → ℝ) → W) (q : ι → ℝ) : W := (2 * ((q u - q v : ℝ) : ℂ)) • Ψ q

/-- **The change along a slanted line, before the limit.** -/
theorem blurred [CompleteSpace W] {u v : ι} {r s : (ι → ℝ) → ℝ} {k : Set (ι → ℝ)} {Ψ : (ι → ℝ) → W} (cr : Continuous r) (cs : Continuous s) (cΨ : Continuous Ψ) (w : Left u v r s k Ψ) (p : ι → ℝ) (T R S : ℝ) {e : ι → ℝ} (he : e = (T * S) • along u + (T * R) • along v) {η : ℝ} (η0 : 0 < η)
    (inside : ∀ τ ∈ Icc (0 : ℝ) 1, Metric.closedBall (p + τ • e) η ⊆ k) (hr : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ x ∈ room, r (near u v (p + τ • e) η 0 x) = R) (hs : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ x ∈ room, s (near u v (p + τ • e) η 0 x) = S) :
    (∫ x, mult bells x • lever u v Ψ (near u v (p + e) η 0 x)) - (∫ x, mult bells x • lever u v Ψ (near u v p η 0 x)) = ∫ τ in (0 : ℝ)..1, ∫ x, mult bells x • (((T * (S - R) : ℝ) : ℂ) • Ψ (near u v (p + τ • e) η 0 x)) := by
  have t := bells_test (ι := ι)
  have c0 := t.cont
  obtain ⟨G, hG⟩ : ∃ G : (ι → ℝ) → ℂ, G = fun q => ((η⁻¹ * (T * S) : ℝ) : ℂ) * mult (step bells u) q + ((η⁻¹ * (T * R) : ℝ) : ℂ) * mult (step bells v) q := ⟨_, rfl⟩
  have cG : Continuous G := by rw [hG]; exact (continuous_const.mul (t.cont₁ u)).add (continuous_const.mul (t.cont₁ v))
  have zG : ∀ q ∉ room, G q = 0 := fun q hq => by rw [hG]; beta_reduce; rw [t.zero₁ u q hq, t.zero₁ v q hq, mul_zero, mul_zero, add_zero]
  obtain ⟨e', he'⟩ : ∃ e' : ι → ℝ, e' = η⁻¹ • e := ⟨_, rfl⟩
  have dG : Slope e' (mult bells) G := by
    have := bells_slant u v (η⁻¹ * (T * S)) (η⁻¹ * (T * R))
    rw [hG, he', he, smul_add, smul_smul, smul_smul]
    exact this
  have sh : ∀ τ x, near u v p η 0 (x + τ • e') = near u v (p + τ • e) η 0 x := fun τ x => by rw [he', he]; exact near_shift u v p η0.ne' _ _ τ x
  have cL : Continuous (lever u v Ψ) := by unfold lever; fun_prop
  have cn : ∀ c : ι → ℝ, Continuous fun x => near u v c η 0 x := fun c => (near_cont u v).comp (f := fun x : ι → ℝ => (c, η, (0 : ℝ), x)) (by fun_prop)
  have one : ∀ τ ∈ Icc (0 : ℝ) 1, ∫ x, mult bells x • (((T * (S - R) : ℝ) : ℂ) • Ψ (near u v (p + τ • e) η 0 x)) = - ∫ x, G x • lever u v Ψ (near u v (p + τ • e) η 0 x) := fun τ hτ => by
    have pl := plane cr cs cΨ w (p + τ • e) η0 (inside τ hτ)
    have i1 : Integrable fun x => mult bells x • (((T * (S - R) : ℝ) : ℂ) • Ψ (near u v (p + τ • e) η 0 x)) := (c0.smul (continuous_const.smul (cΨ.comp (cn _)))).integrable_of_hasCompactSupport (HasCompactSupport.intro room_compact fun x hx => by rw [t.zero x hx, zero_smul])
    have i2 : Integrable fun x => G x • lever u v Ψ (near u v (p + τ • e) η 0 x) := (cG.smul (cL.comp (cn _))).integrable_of_hasCompactSupport (HasCompactSupport.intro room_compact fun x hx => by rw [zG x hx, zero_smul])
    rw [eq_neg_iff_add_eq_zero, ← integral_add i1 i2]
    refine Eq.trans ?_ ((integral_smul (T : ℂ) _).trans ((congrArg (fun z => (T : ℂ) • z) pl).trans (smul_zero _)))
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    beta_reduce
    by_cases hx : x ∈ room
    · rw [hr τ hτ x hx, hs τ hτ x hx, hG, lever]
      push_cast
      module
    · rw [t.zero x hx, zG x hx, t.zero₁ u x hx, t.zero₁ v x hx]
      simp
  have ex := exchange (zero_le_one' ℝ) (D := fun τ x => G (x - τ • e') • lever u v Ψ (near u v p η 0 x)) (k := (fun y : ℝ × (ι → ℝ) => y.2 + y.1 • e') '' (Icc (0 : ℝ) 1 ×ˢ room)) ((isCompact_Icc.prod room_compact).image (by fun_prop))
    (by
      have : Continuous (uncurry fun (τ : ℝ) (x : ι → ℝ) => G (x - τ • e') • lever u v Ψ (near u v p η 0 x)) := by
        show Continuous fun y : ℝ × (ι → ℝ) => G (y.2 - y.1 • e') • lever u v Ψ (near u v p η 0 y.2)
        exact (cG.comp (by fun_prop)).smul ((cL.comp (cn p)).comp continuous_snd)
      exact this.continuousOn) fun τ hτ x hx => by
        have : G (x - τ • e') = 0 := zG _ fun h => hx ⟨(τ, x - τ • e'), ⟨hτ, h⟩, by simp⟩
        beta_reduce
        rw [this, zero_smul]
  have back : ∀ (F : (ι → ℝ) → ℂ) (τ : ℝ), ∫ x, F (x - τ • e') • lever u v Ψ (near u v p η 0 x) = ∫ x, F x • lever u v Ψ (near u v (p + τ • e) η 0 x) := fun F τ => by
    rw [← integral_add_right_eq_self (fun x => F (x - τ • e') • lever u v Ψ (near u v p η 0 x)) (τ • e')]
    simp only [add_sub_cancel_right, sh]
  have inner : ∀ x, ∫ τ in (0 : ℝ)..1, G (x - τ • e') • lever u v Ψ (near u v p η 0 x) = mult bells x • lever u v Ψ (near u v p η 0 x) - mult bells (x - (1 : ℝ) • e') • lever u v Ψ (near u v p η 0 x) := fun x => by
    have d : ∀ τ ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun τ : ℝ => -mult bells (x - τ • e')) (G (x - τ • e')) τ := fun τ _ => by
      have := (dG.line x (-τ)).scomp τ (hasDerivAt_neg τ)
      have := this.neg
      simp only [comp_def, neg_smul, one_smul, neg_neg, ← sub_eq_add_neg] at this
      exact this
    rw [intervalIntegral.integral_smul_const, intervalIntegral.integral_eq_sub_of_hasDerivAt d ((cG.comp (by fun_prop)).intervalIntegrable _ _), zero_smul, sub_zero, ← sub_smul]
    congr 1
    ring
  simp only [inner, back G] at ex
  have j1 : Integrable fun x => mult bells x • lever u v Ψ (near u v p η 0 x) := (c0.smul (cL.comp (cn _))).integrable_of_hasCompactSupport (HasCompactSupport.intro room_compact fun x hx => by rw [t.zero x hx, zero_smul])
  have j2 : Integrable fun x => mult bells (x - (1 : ℝ) • e') • lever u v Ψ (near u v p η 0 x) := by
    refine ((c0.comp (by fun_prop : Continuous fun x : ι → ℝ => x - (1 : ℝ) • e')).smul (cL.comp (cn _))).integrable_of_hasCompactSupport (HasCompactSupport.intro (room_compact.image (by fun_prop : Continuous fun x : ι → ℝ => x + (1 : ℝ) • e')) fun x hx => ?_)
    have : mult bells (x - (1 : ℝ) • e') = 0 := t.zero _ fun h => hx ⟨_, h, by simp⟩
    simp only [comp_def, this, zero_smul]
  rw [integral_sub j1 j2, back, one_smul] at ex
  have o : (∫ τ in (0 : ℝ)..1, ∫ x, mult bells x • (((T * (S - R) : ℝ) : ℂ) • Ψ (near u v (p + τ • e) η 0 x))) = ∫ τ in (0 : ℝ)..1, - ∫ x, G x • lever u v Ψ (near u v (p + τ • e) η 0 x) :=
    intervalIntegral.integral_congr fun τ hτ => one τ (by rwa [uIcc_of_le zero_le_one] at hτ)
  rw [o, intervalIntegral.integral_neg, ex, neg_sub]

/-- **The change along a slanted line.** -/
theorem slanted [CompleteSpace W] {u v : ι} {r s : (ι → ℝ) → ℝ} {k : Set (ι → ℝ)} {Ψ : (ι → ℝ) → W} (cr : Continuous r) (cs : Continuous s) (cΨ : Continuous Ψ) (w : Left u v r s k Ψ) (p : ι → ℝ) (T R S : ℝ) {e : ι → ℝ} (he : e = (T * S) • along u + (T * R) • along v) {ρ : ℝ} (ρ0 : 0 < ρ)
    (inside : ∀ τ ∈ Icc (0 : ℝ) 1, Metric.closedBall (p + τ • e) ρ ⊆ k) (hr : ∀ η, 0 < η → η ≤ ρ → ∀ τ ∈ Icc (0 : ℝ) 1, ∀ x ∈ room, r (near u v (p + τ • e) η 0 x) = R) (hs : ∀ η, 0 < η → η ≤ ρ → ∀ τ ∈ Icc (0 : ℝ) 1, ∀ x ∈ room, s (near u v (p + τ • e) η 0 x) = S) :
    lever u v Ψ (p + e) - lever u v Ψ p = ∫ τ in (0 : ℝ)..1, ((T * (S - R) : ℝ) : ℂ) • Ψ (p + τ • e) := by
  have t := bells_test (ι := ι)
  have c0 := t.cont
  have cL : Continuous (lever u v Ψ) := by unfold lever; fun_prop
  have cn : ∀ c : ι → ℝ, Continuous fun y : ℝ × (ι → ℝ) => near u v c y.1 0 y.2 := fun c => (near_cont u v).comp (f := fun y : ℝ × (ι → ℝ) => (c, y.1, (0 : ℝ), y.2)) (by fun_prop)
  have cF : ∀ c : ι → ℝ, Continuous fun η : ℝ => ∫ x, mult bells x • lever u v Ψ (near u v c η 0 x) := fun c =>
    sum_cont room_compact (show Continuous fun y : ℝ × (ι → ℝ) => mult bells y.2 • lever u v Ψ (near u v c y.1 0 y.2) from (c0.comp continuous_snd).smul (cL.comp (cn c))) fun η x hx => by rw [t.zero x hx, zero_smul]
  have cR : Continuous (uncurry fun (η τ : ℝ) => ∫ x, mult bells x • (((T * (S - R) : ℝ) : ℂ) • Ψ (near u v (p + τ • e) η 0 x))) := by
    show Continuous fun y : ℝ × ℝ => ∫ x, mult bells x • (((T * (S - R) : ℝ) : ℂ) • Ψ (near u v (p + y.2 • e) y.1 0 x))
    refine sum_cont room_compact (show Continuous fun y : (ℝ × ℝ) × (ι → ℝ) => mult bells y.2 • (((T * (S - R) : ℝ) : ℂ) • Ψ (near u v (p + y.1.2 • e) y.1.1 0 y.2)) from ?_) fun η x hx => by rw [t.zero x hx, zero_smul]
    exact (c0.comp continuous_snd).smul (continuous_const.smul (cΨ.comp ((near_cont u v).comp (f := fun y : (ℝ × ℝ) × (ι → ℝ) => (p + y.1.2 • e, y.1.1, (0 : ℝ), y.2)) (by fun_prop))))
  have l := zero_limit (((cF (p + e)).sub (cF p)).sub (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) cR 0 1)) ρ0 fun η η0 ηρ =>
    sub_eq_zero.mpr (blurred cr cs cΨ w p T R S he η0 (fun τ hτ => (Metric.closedBall_subset_closedBall ηρ).trans (inside τ hτ)) (hr η η0 ηρ) (hs η η0 ηρ))
  have n0 : ∀ c x : ι → ℝ, near u v c 0 0 x = c := fun c x => funext fun i => by simp [near]
  obtain ⟨N, N0, hN⟩ := bells_pos (ι := ι)
  simp only [n0, integral_smul_const, hN] at l
  rw [intervalIntegral.integral_smul, ← smul_sub, ← smul_sub, smul_eq_zero] at l
  exact sub_eq_zero.mp (l.resolve_left (by exact_mod_cast N0.ne'))

theorem near_ball {u v : ι} (c : ι → ℝ) {η ρ : ℝ} (η0 : 0 < η) (ηρ : η ≤ ρ) {x : ι → ℝ} (hx : x ∈ room) : near u v c η 0 x ∈ Metric.closedBall c ρ := by
  rw [Metric.mem_closedBall, dist_pi_le_iff (η0.le.trans ηρ)]
  intro i
  have := abs_le.mpr (hx i (mem_univ i))
  rw [Real.dist_eq, near, add_sub_cancel_left, abs_mul]
  split_ifs
  · rw [abs_of_pos η0]; nlinarith [abs_nonneg (x i)]
  · rw [abs_zero, zero_mul]; exact η0.le.trans ηρ

/-- **The change along a slanted line in an open set.** -/
theorem slanted_in [CompleteSpace W] {u v : ι} {r s : (ι → ℝ) → ℝ} {U : Set (ι → ℝ)} (Uo : IsOpen U) {Ψ : (ι → ℝ) → W} (cr : ContinuousOn r U) (cs : ContinuousOn s U) (cΨ : ContinuousOn Ψ U) (fr : Free {u, v} r) (fs : Free {u, v} s)
    (w : ∀ k, IsCompact k → k ⊆ U → Left u v r s k Ψ) (p : ι → ℝ) (T : ℝ) {e : ι → ℝ} (he : e = (T * s p) • along u + (T * r p) • along v) (inside : ∀ τ ∈ Icc (0 : ℝ) 1, p + τ • e ∈ U) :
    lever u v Ψ (p + e) - lever u v Ψ p = ∫ τ in (0 : ℝ)..1, ((T * (s p - r p) : ℝ) : ℂ) • Ψ (p + τ • e) := by
  have Lc : IsCompact ((fun τ : ℝ => p + τ • e) '' Icc 0 1) := isCompact_Icc.image (by fun_prop)
  obtain ⟨ρ, ρ0, hρ⟩ := Lc.exists_cthickening_subset_open Uo (image_subset_iff.mpr inside)
  obtain ⟨k, hk⟩ : ∃ k, k = Metric.cthickening ρ ((fun τ : ℝ => p + τ • e) '' Icc 0 1) := ⟨_, rfl⟩
  have kc : IsCompact k := hk ▸ Lc.cthickening
  have kU : k ⊆ U := hk ▸ hρ
  have ball : ∀ τ ∈ Icc (0 : ℝ) 1, Metric.closedBall (p + τ • e) ρ ⊆ k := fun τ hτ => hk ▸ Metric.closedBall_subset_cthickening (mem_image_of_mem (fun τ : ℝ => p + τ • e) hτ) ρ
  obtain ⟨χ, k', sχ, χ1, kc', kU', z⟩ := cut Uo kc kU 0
  have cχ := sχ.continuous
  have glued : ∀ {g : (ι → ℝ) → ℝ}, ContinuousOn g U → Continuous fun q => χ q * g q := fun cg => glue Uo kc' kU' (cχ.continuousOn.mul cg) fun q hq => by rw [z q hq, zero_mul]
  have cΨ' : Continuous fun q => (χ q : ℂ) • Ψ q := glue Uo kc' kU' ((Complex.continuous_ofReal.comp cχ).continuousOn.smul cΨ) fun q hq => by rw [z q hq, Complex.ofReal_zero, zero_smul]
  have w' : Left u v (fun q => χ q * r q) (fun q => χ q * s q) k fun q => (χ q : ℂ) • Ψ q := fun I Ic Ik b t => by
    refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)) (w k kc kU I Ic Ik b t)
    have tt := mult_test (fun i => (Ic i).isClosed) fun i => (t i).less (by omega : 2 ≤ 4)
    by_cases hq : q ∈ univ.pi I
    · simp only [χ1 q (Ik hq), one_mul, Complex.ofReal_one, one_smul]
    · simp [tt.zero q hq, tt.zero₁ u q hq, tt.zero₁ v q hq]
  have same : ∀ {g : (ι → ℝ) → ℝ}, Free {u, v} g → ∀ η, 0 < η → η ≤ ρ → ∀ τ ∈ Icc (0 : ℝ) 1, ∀ x ∈ room, χ (near u v (p + τ • e) η 0 x) * g (near u v (p + τ • e) η 0 x) = g p := fun fg η η0 ηρ τ hτ x hx => by
    rw [χ1 _ (ball τ hτ (near_ball _ η0 ηρ hx)), one_mul]
    refine fg _ _ fun i hi => ?_
    have h1 : i ≠ u := fun h => hi (Or.inl h)
    have h2 : i ≠ v := fun h => hi (Or.inr h)
    simp [near, he, h1, h2, along_other h1, along_other h2]
  have stay : ∀ τ ∈ Icc (0 : ℝ) 1, (χ (p + τ • e) : ℂ) • Ψ (p + τ • e) = Ψ (p + τ • e) := fun τ hτ => by rw [χ1 _ (ball τ hτ (Metric.mem_closedBall_self ρ0.le)), Complex.ofReal_one, one_smul]
  have := slanted (glued cr) (glued cs) cΨ' w' p T (r p) (s p) he ρ0 ball (same fr) (same fs)
  have o0 := stay 0 (left_mem_Icc.mpr zero_le_one)
  have o1 := stay 1 (right_mem_Icc.mpr zero_le_one)
  rw [zero_smul, add_zero] at o0
  rw [one_smul] at o1
  simp only [lever, o0, o1] at this
  rw [lever, lever, this]
  exact intervalIntegral.integral_congr fun τ hτ => by
    rw [uIcc_of_le zero_le_one] at hτ
    rw [stay τ hτ]

omit [InnerProductSpace ℂ W] in
/-- **A bounded function for which `2 x h` changes by the sum of `h` is zero.** The rule is asked only where `h` is not zero. -/
theorem dies [NormedSpace ℝ W] {h : ℝ → W} (c : Continuous h) (rule : ∀ a b, 0 < a → a < b → b ≤ 1 → (∀ x ∈ Icc a b, h x ≠ 0) → (2 * b) • h b - (2 * a) • h a = ∫ x in a..b, h x) : h 1 = 0 := by
  by_contra h1
  have Zc : IsCompact (Icc (0 : ℝ) 1 ∩ {x | x • h x = 0}) := isCompact_Icc.inter_right (isClosed_singleton.preimage (continuous_id.smul c))
  obtain ⟨a₀, ⟨⟨a0, a1⟩, hz⟩, top⟩ := Zc.exists_isGreatest ⟨0, left_mem_Icc.mpr zero_le_one, zero_smul _ _⟩
  have hz : a₀ • h a₀ = 0 := hz
  have lt : a₀ < 1 := lt_of_le_of_ne a1 fun e => h1 (by rw [e, one_smul] at hz; exact hz)
  have ne : ∀ x, a₀ < x → x ≤ 1 → h x ≠ 0 := fun x hx hx' e => absurd (top ⟨⟨a0.trans hx.le, hx'⟩, (by rw [e, smul_zero] : x • h x = 0)⟩) (not_le.mpr hx)
  have rule' : ∀ b, a₀ < b → b ≤ 1 → (2 * b) • h b = ∫ x in a₀..b, h x := fun b hb hb' => by
    have cI : Continuous fun ε : ℝ => ∫ x in (a₀ + ε)..b, h x := by
      have : (fun ε : ℝ => ∫ x in (a₀ + ε)..b, h x) = fun ε : ℝ => -∫ x in b..(a₀ + ε), h x := funext fun ε => intervalIntegral.integral_symm _ _
      rw [this]
      exact ((intervalIntegral.continuous_primitive (fun _ _ => c.intervalIntegrable _ _) b).comp (by fun_prop : Continuous fun ε : ℝ => a₀ + ε)).neg
    have l := zero_limit (H := fun ε => (2 * b) • h b - (2 * (a₀ + ε)) • h (a₀ + ε) - ∫ x in (a₀ + ε)..b, h x) ((continuous_const.sub (by fun_prop)).sub cI) (half_pos (sub_pos.mpr hb)) fun ε ε0 hε =>
      sub_eq_zero.mpr (rule (a₀ + ε) b (by linarith) (by linarith) hb' fun x hx => ne x (by linarith [hx.1]) (hx.2.trans hb'))
    beta_reduce at l
    rw [add_zero, mul_smul 2 a₀, hz, smul_zero, sub_zero, sub_eq_zero] at l
    exact l
  obtain ⟨m, hm, max⟩ := (isCompact_Icc (a := a₀) (b := 1)).exists_isMaxOn ⟨1, right_mem_Icc.mpr a1⟩ c.norm.continuousOn
  have M0 : 0 < ‖h m‖ := (norm_pos_iff.mpr h1).trans_le (max (right_mem_Icc.mpr a1))
  have half : ∀ b ∈ Ioc a₀ 1, ‖h b‖ ≤ ‖h m‖ / 2 := fun b hb => by
    have b0 : 0 < b := a0.trans_lt hb.1
    have e := congrArg norm (rule' b hb.1 hb.2)
    rw [norm_smul, Real.norm_of_nonneg (by positivity)] at e
    have le := intervalIntegral.norm_integral_le_of_norm_le_const (a := a₀) (b := b) (C := ‖h m‖) (f := h) fun x hx => by
      rw [uIoc_of_le hb.1.le] at hx
      exact max ⟨hx.1.le, hx.2.trans hb.2⟩
    rw [← e, abs_of_pos (sub_pos.mpr hb.1)] at le
    nlinarith
  have all : closure (Ioc a₀ 1) ⊆ {b | ‖h b‖ ≤ ‖h m‖ / 2} := closure_minimal half (isClosed_le c.norm continuous_const)
  rw [closure_Ioc lt.ne] at all
  have : ‖h m‖ ≤ ‖h m‖ / 2 := all hm
  linarith

/-- The point with equal fields on the slanted line through `p`. -/
noncomputable def meet (u v : ι) (r s : ℝ) (p : ι → ℝ) : ι → ℝ := p - ((p u - p v) / (s - r)) • (s • along u + r • along v)

/-- **The state is zero along the slanted lines.** The equation with one slope is asked only where the state is not zero, and the line from the point with equal fields to `p` has to be in `U`. -/
theorem line_zero [CompleteSpace W] {u v : ι} (uv : u ≠ v) {r s : (ι → ℝ) → ℝ} {U : Set (ι → ℝ)} (Uo : IsOpen U) {Ψ : (ι → ℝ) → W} (cΨ : ContinuousOn Ψ U) (cr : ContinuousOn r (U ∩ {q | Ψ q ≠ 0})) (cs : ContinuousOn s (U ∩ {q | Ψ q ≠ 0})) (fr : Free {u, v} r) (fs : Free {u, v} s)
    (w : ∀ k, IsCompact k → k ⊆ U ∩ {q | Ψ q ≠ 0} → Left u v r s k Ψ) {p : ι → ℝ} (apart : p u ≠ p v) (differ : r p ≠ s p) (inside : segment ℝ (meet u v (r p) (s p) p) p ⊆ U) : Ψ p = 0 := by
  have Uo' : IsOpen (U ∩ {q | Ψ q ≠ 0}) := cΨ.isOpen_inter_preimage Uo isOpen_ne
  obtain ⟨R, hR⟩ : ∃ R, R = r p := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = s p := ⟨_, rfl⟩
  rw [← hR, ← hS] at inside differ
  have δ0 : S - R ≠ 0 := sub_ne_zero.mpr (Ne.symm differ)
  obtain ⟨T, hT⟩ : ∃ T, T = (p u - p v) / (S - R) := ⟨_, rfl⟩
  have T0 : T ≠ 0 := hT ▸ div_ne_zero (sub_ne_zero.mpr apart) δ0
  obtain ⟨d, hd⟩ : ∃ d : ι → ℝ, d = S • along u + R • along v := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = meet u v R S p := ⟨_, rfl⟩
  have pm : p = m + (1 * T) • d := by rw [hm, meet, ← hT, ← hd, one_mul, sub_add_cancel]
  have du : d u = S := by simp [hd, along_self, along_other uv]
  have dv : d v = R := by simp [hd, along_self, along_other (Ne.symm uv)]
  have m0 : m u - m v = 0 := by
    have : (S - R) * T = p u - p v := by rw [hT]; field_simp
    simp only [hm, meet, ← hT, ← hd, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, du, dv]
    linarith
  have seg : ∀ x ∈ Icc (0 : ℝ) 1, m + (x * T) • d ∈ U := fun x hx => inside (by
    rw [segment_eq_image', ← hm]
    refine ⟨x, hx, ?_⟩
    have : p - m = T • d := by rw [pm]; simp
    beta_reduce
    rw [this, smul_smul])
  have off : ∀ x : ℝ, ∀ i ∉ ({u, v} : Set ι), (m + (x * T) • d) i = p i := fun x i hi => by
    have h1 : i ≠ u := fun h => hi (Or.inl h)
    have h2 : i ≠ v := fun h => hi (Or.inr h)
    rw [pm]
    simp [hd, along_other h1, along_other h2]
  obtain ⟨h, hh⟩ : ∃ h : ℝ → W, h = IccExtend (zero_le_one' ℝ) fun x : Icc (0 : ℝ) 1 => Ψ (m + ((x : ℝ) * T) • d) := ⟨_, rfl⟩
  have at_ : ∀ x ∈ Icc (0 : ℝ) 1, h x = Ψ (m + (x * T) • d) := fun x hx => by rw [hh, IccExtend_of_mem _ _ hx]
  have ch : Continuous h := by
    rw [hh]
    refine Continuous.Icc_extend' ?_
    exact cΨ.comp_continuous (by fun_prop) fun x => seg x x.2
  have := dies ch fun a b a0 ab b1 nz => by
    have ia : a ∈ Icc (0 : ℝ) 1 := ⟨a0.le, ab.le.trans b1⟩
    have ib : b ∈ Icc (0 : ℝ) 1 := ⟨a0.le.trans ab.le, b1⟩
    have mid : ∀ τ : ℝ, m + (a * T) • d + τ • (((b - a) * T) • d) = m + ((a + (b - a) * τ) * T) • d := fun τ => by module
    have into : ∀ τ ∈ Icc (0 : ℝ) 1, a + (b - a) * τ ∈ Icc a b := fun τ hτ => ⟨by nlinarith [hτ.1], by nlinarith [hτ.2]⟩
    have ra : r (m + (a * T) • d) = R := (fr _ _ (off a)).trans hR.symm
    have sa : s (m + (a * T) • d) = S := (fs _ _ (off a)).trans hS.symm
    have sl := slanted_in Uo' cr cs (cΨ.mono inter_subset_left) fr fs w (m + (a * T) • d) ((b - a) * T) (e := ((b - a) * T) • d) (by rw [ra, sa, hd, smul_add, smul_smul, smul_smul]) fun τ hτ => by
      have i := into τ hτ
      have i' : a + (b - a) * τ ∈ Icc (0 : ℝ) 1 := ⟨a0.le.trans i.1, i.2.trans b1⟩
      rw [mid]
      exact ⟨seg _ i', by rw [mem_setOf_eq, ← at_ _ i']; exact nz _ i⟩
    have lv : ∀ x : ℝ, lever u v Ψ (m + (x * T) • d) = ((2 * (x * T * (S - R)) : ℝ) : ℂ) • Ψ (m + (x * T) • d) := fun x => by
      rw [lever]
      have : (m + (x * T) • d) u - (m + (x * T) • d) v = x * T * (S - R) := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, du, dv]
        linarith
      rw [this]
      push_cast
      rfl
    have e1 := mid 1
    rw [one_smul, mul_one, add_sub_cancel] at e1
    rw [e1, lv, lv, ra, sa, ← at_ a ia, ← at_ b ib] at sl
    have i3 : (∫ τ in (0 : ℝ)..1, ((((b - a) * T * (S - R) : ℝ)) : ℂ) • Ψ (m + (a * T) • d + τ • (((b - a) * T) • d))) = ((T * (S - R) : ℝ) : ℂ) • ∫ x in a..b, h x := by
      have c := intervalIntegral.smul_integral_comp_add_mul (a := 0) (b := 1) (f := h) (b - a) a
      rw [mul_zero, add_zero, mul_one, add_sub_cancel] at c
      rw [← c, intervalIntegral.integral_smul, ← Complex.coe_smul (b - a), smul_smul]
      have : ((b - a) * T * (S - R) : ℝ) = T * (S - R) * (b - a) := by ring
      rw [this, Complex.ofReal_mul]
      congr 1
      refine intervalIntegral.integral_congr fun τ hτ => ?_
      rw [uIcc_of_le zero_le_one] at hτ
      have i := into τ hτ
      rw [mid, at_ _ ⟨a0.le.trans i.1, i.2.trans b1⟩]
    rw [i3] at sl
    have n0 : ((T * (S - R) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast mul_ne_zero T0 δ0
    refine smul_right_injective W n0 ?_
    show ((T * (S - R) : ℝ) : ℂ) • _ = ((T * (S - R) : ℝ) : ℂ) • _
    rw [← sl, ← Complex.coe_smul, ← Complex.coe_smul]
    push_cast
    module
  rwa [at_ 1 (right_mem_Icc.mpr zero_le_one), ← pm] at this

/-! ### Part F. Two equations with any two potentials -/

/-- What adds up to zero with all products of functions of one variable is zero. -/
theorem pointed [CompleteSpace W] [Nonempty ι] {O : Set (ι → ℝ)} (Oo : IsOpen O) {F : (ι → ℝ) → W} (cF : ContinuousOn F O)
    (z : ∀ I : ι → Set ℝ, (∀ i, IsCompact (I i)) → univ.pi I ⊆ O → ∀ b : ι → ℝ → ℝ, (∀ i, Tame 4 (I i) (b i)) → ∫ q, mult b q • F q = 0) {q : ι → ℝ} (hq : q ∈ O) : F q = 0 := by
  obtain ⟨u⟩ := ‹Nonempty ι›
  obtain ⟨ρ, ρ0, hρ⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (Oo.mem_nhds hq)
  have kc := isCompact_closedBall q ρ
  obtain ⟨χ, k', sχ, χ1, kc', kU', zχ⟩ := cut Oo kc hρ 0
  have cF' : Continuous fun p => (χ p : ℂ) • F p := glue Oo kc' kU' ((Complex.continuous_ofReal.comp sχ.continuous).continuousOn.smul cF) fun q hq => by rw [zχ q hq, Complex.ofReal_zero, zero_smul]
  have t := bells_test (ι := ι)
  have cn : Continuous fun p : ℝ × (ι → ℝ) => near u u q p.1 p.1 p.2 := (near_cont u u).comp (f := fun p : ℝ × (ι → ℝ) => (q, p.1, p.1, p.2)) (by fun_prop)
  have l := zero_limit (H := fun ε => ∫ x, mult bells x • ((χ (near u u q ε ε x) : ℂ) • F (near u u q ε ε x)))
    (sum_cont room_compact (show Continuous fun y : ℝ × (ι → ℝ) => mult bells y.2 • ((χ (near u u q y.1 y.1 y.2) : ℂ) • F (near u u q y.1 y.1 y.2)) from (t.cont.comp continuous_snd).smul (cF'.comp cn)) fun ε x hx => by rw [t.zero x hx, zero_smul]) ρ0 fun ε ε0 ερ => by
      have T := small_tame u u q ε0 ε0
      have sub : (univ.pi fun i => Icc (q i - if i = u ∨ i = u then ε else ε) (q i + if i = u ∨ i = u then ε else ε)) ⊆ Metric.closedBall q ρ := fun p hp => by
        rw [Metric.mem_closedBall, dist_pi_le_iff ρ0.le]
        intro i
        have := hp i (mem_univ i)
        simp only [ite_self, mem_Icc] at this
        rw [Real.dist_eq, abs_le]
        constructor <;> linarith [this.1, this.2]
      have tt := mult_test (fun i => isClosed_Icc) fun i => (T i).less (by omega : 2 ≤ 4)
      have z0 := z _ (fun i => isCompact_Icc) (sub.trans hρ) _ T
      have z1 : ∫ p, mult (small_bells u u q ε ε) p • ((χ p : ℂ) • F p) = 0 := by
        refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)) z0
        by_cases hp : p ∈ univ.pi fun i => Icc (q i - if i = u ∨ i = u then ε else ε) (q i + if i = u ∨ i = u then ε else ε)
        · simp only [χ1 p (sub hp), Complex.ofReal_one, one_smul]
        · simp only [tt.zero p hp, zero_smul]
      have := scaled u u q ε0 ε0 (tt.cont.smul cF') z1
      simpa only [small_at u u q ε0 ε0] using this
  have n0 : ∀ x : ι → ℝ, near u u q 0 0 x = q := fun x => funext fun i => by simp [near]
  obtain ⟨N, N0, hN⟩ := bells_pos (ι := ι)
  simp only [n0, integral_smul_const, hN, χ1 q (Metric.mem_closedBall_self ρ0.le), Complex.ofReal_one, one_smul] at l
  exact (smul_eq_zero.mp l).resolve_left (by exact_mod_cast N0.ne')

/-- The usual equation with a constant diagonal metric gives the weak one. -/
theorem moved_over [CompleteSpace W] {O k : Set (ι → ℝ)} (Oo : IsOpen O) (kc : IsCompact k) (kO : k ⊆ O) {σ : ι → ℝ} {P : (ι → ℝ) → ℂ} {Ψ : (ι → ℝ) → W} {Ψ₁ Ψ₂ : ι → (ι → ℝ) → W} (c : ContinuousOn Ψ O) (c₁ : ∀ i, ContinuousOn (Ψ₁ i) O) (c₂ : ∀ i, ContinuousOn (Ψ₂ i) O)
    (d : ∀ i, SlopeOn O (along i) Ψ (Ψ₁ i)) (d₁ : ∀ i, SlopeOn O (along i) (Ψ₁ i) (Ψ₂ i)) (e : ∀ q ∈ O, ∑ i, (σ i : ℂ) • Ψ₂ i q = P q • Ψ q) :
    Weakly σ (fun q => (0 : W →L[ℂ] W) + ((1 : ℂ) * P q) • ContinuousLinearMap.id ℂ W) k Ψ := fun f f₁ f₂ t => by
  have i1 : ∀ i, Integrable fun q => f₂ i i q • Ψ q := fun i => small Oo kc kO ((t.cont₂ i i).continuousOn.smul c) fun q hq => by rw [t.zero₂ i i q hq, zero_smul]
  have i2 : ∀ i, Integrable fun q => f₁ i q • Ψ₁ i q := fun i => small Oo kc kO ((t.cont₁ i).continuousOn.smul (c₁ i)) fun q hq => by rw [t.zero₁ i q hq, zero_smul]
  have i3 : ∀ i, Integrable fun q => f q • Ψ₂ i q := fun i => small Oo kc kO (t.cont.continuousOn.smul (c₂ i)) fun q hq => by rw [t.zero q hq, zero_smul]
  have each : ∀ i, ∫ q, f₂ i i q • Ψ q = ∫ q, f q • Ψ₂ i q := fun i => by
    have p1 := parts Oo kc kO (t.cont₁ i).continuousOn (t.cont₂ i i).continuousOn c (c₁ i) (t.zero₁ i) (t.zero₂ i i) (fun q _ => t.slope₁ i i q) (d i)
    have p2 := parts Oo kc kO t.cont.continuousOn (t.cont₁ i).continuousOn (c₁ i) (c₂ i) t.zero (t.zero₁ i) (fun q _ => t.slope i q) (d₁ i)
    rw [integral_add (i1 i) (i2 i)] at p1
    rw [integral_add (i2 i) (i3 i)] at p2
    rw [eq_neg_of_add_eq_zero_left p1, eq_neg_of_add_eq_zero_right p2]
  have l : ∫ q, twice σ f₂ q • Ψ q = ∑ i, (σ i : ℂ) • ∫ q, f₂ i i q • Ψ q := by
    have j : ∀ i, Integrable fun q => (σ i : ℂ) • f₂ i i q • Ψ q := fun i => (i1 i).smul _
    simp only [twice, Finset.sum_smul, mul_smul]
    rw [integral_finset_sum _ fun i _ => j i]
    exact Finset.sum_congr rfl fun i _ => integral_smul _ _
  have r : ∫ q, ∑ i, (σ i : ℂ) • f q • Ψ₂ i q = ∑ i, (σ i : ℂ) • ∫ q, f q • Ψ₂ i q := by
    have j : ∀ i, Integrable fun q => (σ i : ℂ) • f q • Ψ₂ i q := fun i => (i3 i).smul _
    rw [integral_finset_sum _ fun i _ => j i]
    exact Finset.sum_congr rfl fun i _ => integral_smul _ _
  rw [l, Finset.sum_congr rfl fun i _ => by rw [each i], ← r]
  refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
  beta_reduce
  by_cases hq : q ∈ k
  · simp only [smul_comm _ (f q), ← Finset.smul_sum, e q (kO hq), zero_add, one_mul, ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply]
  · simp [t.zero q hq]

/-- A product of functions of one variable times a slope of a potential, by parts. -/
theorem by_parts [CompleteSpace W] {O k : Set (ι → ℝ)} (Oo : IsOpen O) (kc : IsCompact k) (kO : k ⊆ O) {P g : (ι → ℝ) → ℂ} {P₁ g₁ : ι → (ι → ℝ) → ℂ} {P₂ g₂ : ι → ι → (ι → ℝ) → ℂ} (n : Nice P P₁ P₂) (t : Test k g g₁ g₂) {Ψ : (ι → ℝ) → W} {Ψ₁ : ι → (ι → ℝ) → W}
    (c : ContinuousOn Ψ O) (c₁ : ∀ i, ContinuousOn (Ψ₁ i) O) (d : ∀ i, SlopeOn O (along i) Ψ (Ψ₁ i)) (ρ : ι → ℝ) :
    Integrable (fun q => ∑ i, (2 * (ρ i : ℂ)) • ((g₁ i q * P₁ i q + g q * P₂ i i q) • Ψ q + (g q * P₁ i q) • Ψ₁ i q)) ∧ ∫ q, ∑ i, (2 * (ρ i : ℂ)) • ((g₁ i q * P₁ i q + g q * P₂ i i q) • Ψ q + (g q * P₁ i q) • Ψ₁ i q) = 0 := by
  have k1 : ∀ i, ContinuousOn (fun q => g q * P₁ i q) O := fun i => (t.cont.mul (n.cont₁ i)).continuousOn
  have k2 : ∀ i, ContinuousOn (fun q => g₁ i q * P₁ i q + g q * P₂ i i q) O := fun i => (((t.cont₁ i).mul (n.cont₁ i)).add (t.cont.mul (n.cont₂ i i))).continuousOn
  have z1 : ∀ i, ∀ q ∉ k, g q * P₁ i q = 0 := fun i q hq => by rw [t.zero q hq, zero_mul]
  have z2 : ∀ i, ∀ q ∉ k, g₁ i q * P₁ i q + g q * P₂ i i q = 0 := fun i q hq => by rw [t.zero q hq, t.zero₁ i q hq, zero_mul, zero_mul, add_zero]
  have i1 : ∀ i, Integrable fun q => (g₁ i q * P₁ i q + g q * P₂ i i q) • Ψ q + (g q * P₁ i q) • Ψ₁ i q := fun i => small Oo kc kO (((k2 i).smul c).add ((k1 i).smul (c₁ i))) fun q hq => by rw [z1 i q hq, z2 i q hq, zero_smul, zero_smul, add_zero]
  have i2 : ∀ i, Integrable fun q => (2 * (ρ i : ℂ)) • ((g₁ i q * P₁ i q + g q * P₂ i i q) • Ψ q + (g q * P₁ i q) • Ψ₁ i q) := fun i => (i1 i).smul _
  refine ⟨integrable_finset_sum _ fun i _ => i2 i, ?_⟩
  rw [integral_finset_sum _ fun i _ => i2 i]
  refine Finset.sum_eq_zero fun i _ => (integral_smul _ _).trans ?_
  rw [parts Oo kc kO (k1 i) (k2 i) c (c₁ i) (z1 i) (z2 i) (fun q _ => slope_times (t.slope i) (n.slope₁ i i) q) (d i), smul_zero]

/-- **Two equations with any two potentials leave an equation with one slope.** Let `Ψ` have continuous slopes and solve `∑ σ ∂²Ψ = P Ψ` and `∑ τ ∂²Ψ = Q Ψ` on the open set `O`, with constant numbers `σ`, `τ` and potentials with two slopes (`P = K² V x`, `Q = K² V y` for two places). Then

`2 ∑ (σ ∂Q - τ ∂P) ∂Ψ + (∑ σ ∂²Q - ∑ τ ∂²P) Ψ = 0`. -/
theorem crossing [CompleteSpace W] [Nonempty ι] {O : Set (ι → ℝ)} (Oo : IsOpen O) {σ τ : ι → ℝ} {P Q : (ι → ℝ) → ℂ} {P₁ Q₁ : ι → (ι → ℝ) → ℂ} {P₂ Q₂ : ι → ι → (ι → ℝ) → ℂ} (nP : Nice P P₁ P₂) (nQ : Nice Q Q₁ Q₂)
    {Ψ : (ι → ℝ) → W} {Ψ₁ Ψ₂ : ι → (ι → ℝ) → W} (c : ContinuousOn Ψ O) (c₁ : ∀ i, ContinuousOn (Ψ₁ i) O) (c₂ : ∀ i, ContinuousOn (Ψ₂ i) O) (d : ∀ i, SlopeOn O (along i) Ψ (Ψ₁ i)) (d₁ : ∀ i, SlopeOn O (along i) (Ψ₁ i) (Ψ₂ i))
    (e : ∀ q ∈ O, ∑ i, (σ i : ℂ) • Ψ₂ i q = P q • Ψ q) (e' : ∀ q ∈ O, ∑ i, (τ i : ℂ) • Ψ₂ i q = Q q • Ψ q) :
    ∀ q ∈ O, ∑ i, (2 * ((σ i : ℂ) * Q₁ i q - (τ i : ℂ) * P₁ i q)) • Ψ₁ i q + (twice σ Q₂ q - twice τ P₂ q) • Ψ q = 0 := fun q hq => by
  have tw : ∀ (ρ : ι → ℝ) {R : (ι → ℝ) → ℂ} {R₁ : ι → (ι → ℝ) → ℂ} {R₂ : ι → ι → (ι → ℝ) → ℂ}, Nice R R₁ R₂ → Continuous (twice ρ R₂) := fun ρ _ _ _ n => continuous_finset_sum _ fun i _ => continuous_const.mul (n.cont₂ i i)
  refine pointed Oo (F := fun q => ∑ i, (2 * ((σ i : ℂ) * Q₁ i q - (τ i : ℂ) * P₁ i q)) • Ψ₁ i q + (twice σ Q₂ q - twice τ P₂ q) • Ψ q)
    ((continuousOn_finset_sum _ fun i _ => (continuous_const.mul ((continuous_const.mul (nQ.cont₁ i)).sub (continuous_const.mul (nP.cont₁ i)))).continuousOn.smul (c₁ i)).add (((tw σ nQ).sub (tw τ nP)).continuousOn.smul c)) (fun I Ic IO b t => ?_) hq
  have kc := isCompact_univ_pi Ic
  have T := mult_test (fun i => (Ic i).isClosed) fun i => (t i).less (by omega : 2 ≤ 4)
  have l := left_mult Oo Ic IO (I := univ) (J := univ) (fun i _ => mem_univ i) (fun i _ => mem_univ i) (A := fun _ => 0) (B := fun _ => 0) (r := fun _ => 1) (s := fun _ => 1) c continuousOn_const continuousOn_const continuousOn_const continuousOn_const
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) nP nQ (fun _ _ _ => rfl) (moved_over Oo kc IO c c₁ c₂ d d₁ e) (moved_over Oo kc IO c c₁ c₂ d d₁ e') t
  obtain ⟨i1, z1⟩ := by_parts Oo kc IO nP T c c₁ d τ
  obtain ⟨i2, z2⟩ := by_parts Oo kc IO nQ T c c₁ d σ
  have bo : ∀ (ρ : ι → ℝ) {R : (ι → ℝ) → ℂ} {R₁ : ι → (ι → ℝ) → ℂ} {R₂ : ι → ι → (ι → ℝ) → ℂ}, Nice R R₁ R₂ → Continuous (both ρ (fun i => mult (step b i)) R₁) := fun ρ _ _ _ n => continuous_finset_sum _ fun i _ => continuous_const.mul ((T.cont₁ i).mul (n.cont₁ i))
  have zb : ∀ (ρ : ι → ℝ) (R₁ : ι → (ι → ℝ) → ℂ), ∀ q ∉ univ.pi I, both ρ (fun i => mult (step b i)) R₁ q = 0 := fun ρ R₁ q hq => Finset.sum_eq_zero fun i _ => by beta_reduce; rw [T.zero₁ i q hq, zero_mul, mul_zero]
  have i3 : Integrable fun q => (((1 : ℂ) * (mult b q * twice τ P₂ q + 2 * both τ (fun i => mult (step b i)) P₁ q)) - ((1 : ℂ) * (mult b q * twice σ Q₂ q + 2 * both σ (fun i => mult (step b i)) Q₁ q))) • Ψ q := by
    refine small Oo kc IO (ContinuousOn.smul (Continuous.continuousOn ?_) c) fun q hq => by rw [T.zero q hq, zb τ P₁ q hq, zb σ Q₁ q hq]; simp
    exact (continuous_const.mul ((T.cont.mul (tw τ nP)).add (continuous_const.mul (bo τ nP)))).sub (continuous_const.mul ((T.cont.mul (tw σ nQ)).add (continuous_const.mul (bo σ nQ))))
  have i4 := i3.sub i1
  have all := integral_add i4 i2
  have all' := integral_sub i3 i1
  simp only [Pi.sub_apply] at all all'
  rw [all', l, z1, z2, sub_zero, add_zero] at all
  refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)) all
  beta_reduce
  have s : ∀ (ρ : ι → ℝ) (R₁ : ι → (ι → ℝ) → ℂ) (R₂ : ι → ι → (ι → ℝ) → ℂ), ∑ i, (2 * (ρ i : ℂ)) • ((mult (step b i) q * R₁ i q + mult b q * R₂ i i q) • Ψ q + (mult b q * R₁ i q) • Ψ₁ i q)
      = (2 * both ρ (fun i => mult (step b i)) R₁ q + 2 * (mult b q * twice ρ R₂ q)) • Ψ q + mult b q • ∑ i, (2 * ((ρ i : ℂ) * R₁ i q)) • Ψ₁ i q := fun ρ R₁ R₂ => by
    simp only [both, twice, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_smul, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by module
  rw [s, s]
  simp only [mul_sub, sub_smul, Finset.sum_sub_distrib]
  module

/-- **A joint state is zero where the slopes of the two potentials fit and the second slopes do not.** -/
theorem crossing_zero [CompleteSpace W] [Nonempty ι] {O : Set (ι → ℝ)} (Oo : IsOpen O) {σ τ : ι → ℝ} {P Q : (ι → ℝ) → ℂ} {P₁ Q₁ : ι → (ι → ℝ) → ℂ} {P₂ Q₂ : ι → ι → (ι → ℝ) → ℂ} (nP : Nice P P₁ P₂) (nQ : Nice Q Q₁ Q₂)
    {Ψ : (ι → ℝ) → W} {Ψ₁ Ψ₂ : ι → (ι → ℝ) → W} (c : ContinuousOn Ψ O) (c₁ : ∀ i, ContinuousOn (Ψ₁ i) O) (c₂ : ∀ i, ContinuousOn (Ψ₂ i) O) (d : ∀ i, SlopeOn O (along i) Ψ (Ψ₁ i)) (d₁ : ∀ i, SlopeOn O (along i) (Ψ₁ i) (Ψ₂ i))
    (e : ∀ q ∈ O, ∑ i, (σ i : ℂ) • Ψ₂ i q = P q • Ψ q) (e' : ∀ q ∈ O, ∑ i, (τ i : ℂ) • Ψ₂ i q = Q q • Ψ q) {q : ι → ℝ} (hq : q ∈ O) (fits : ∀ i, (σ i : ℂ) * Q₁ i q = (τ i : ℂ) * P₁ i q) (differ : twice σ Q₂ q ≠ twice τ P₂ q) : Ψ q = 0 := by
  have := crossing Oo nP nQ c c₁ c₂ d d₁ e e' q hq
  simp only [fits, sub_self, mul_zero, zero_smul, Finset.sum_const_zero, zero_add] at this
  exact (smul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr differ)

/-! ### Part G. Two places with a field -/

/-- The signs of the equation of one place: the field `u` counts with plus, the size `a` with minus. -/
def signs (a u : ι) (i : ι) : ℝ := along u i - along a i

/-- The square of the difference of the two fields. -/
def square (u v : ι) (q : ι → ℝ) : ℂ := (((q u - q v) ^ 2 : ℝ) : ℂ)

/-- The slopes of the square. -/
def square₁ (u v i : ι) (q : ι → ℝ) : ℂ := ((2 * (q u - q v) * (along i u - along i v) : ℝ) : ℂ)

/-- The second slopes of the square. -/
def square₂ (u v i j : ι) (_ : ι → ℝ) : ℂ := ((2 * (along j u - along j v) * (along i u - along i v) : ℝ) : ℂ)

omit [Fintype ι] in
theorem square_nice (u v : ι) : Nice (square u v) (square₁ u v) (square₂ u v) where
  cont := by unfold square; fun_prop
  cont₁ i := by unfold square₁; fun_prop
  cont₂ i j := by unfold square₂; fun_prop
  slope i q := by
    have d : HasDerivAt (fun t : ℝ => (q + t • along i) u - (q + t • along i) v) (along i u - along i v) 0 := by
      have a : ∀ j, HasDerivAt (fun t : ℝ => (q + t • along i) j) (along i j) 0 := fun j => by simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (along i j)).const_add (q j)
      exact (a u).sub (a v)
    have := (d.pow 2).ofReal_comp
    simp only [zero_smul, add_zero, Nat.add_one_sub_one, pow_one, Nat.cast_ofNat] at this
    exact this
  slope₁ i j q := by
    have d : HasDerivAt (fun t : ℝ => (q + t • along j) u - (q + t • along j) v) (along j u - along j v) 0 := by
      have a : ∀ l, HasDerivAt (fun t : ℝ => (q + t • along j) l) (along j l) 0 := fun l => by simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (along j l)).const_add (q l)
      exact (a u).sub (a v)
    exact ((d.const_mul 2).mul_const _).ofReal_comp

theorem signs_sum (a u : ι) (g : ι → ℂ) : ∑ i, (signs a u i : ℂ) * g i = g u - g a := by
  simp only [signs, Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib]
  rw [Movingwave.only g u, Movingwave.only g a]

/-- **Two equations for two places with fields `u` and `v` leave the equation with one slope.** `a` and `b` are the sizes. The right side of the first equation is `A + r (q u - q v)²`, that of the second `B + s (q u - q v)²`. `A` and `r` do not depend on `b` and `v`, and `B` and `s` not on `a` and `u`. -/
theorem left_pair [CompleteSpace W] {a u b v : ι} (uv : u ≠ v) (av : a ≠ v) (au : a ≠ u) (bu : b ≠ u) (bv : b ≠ v) {U : Set (ι → ℝ)} (Uo : IsOpen U) {A B : (ι → ℝ) → W →L[ℂ] W} {r s : (ι → ℝ) → ℝ} {Ψ : (ι → ℝ) → W}
    (cΨ : ContinuousOn Ψ U) (cA : ContinuousOn A U) (cB : ContinuousOn B U) (cr : ContinuousOn r U) (cs : ContinuousOn s U) (fA : Free {b, v} A) (fr : Free {b, v} r) (fB : Free {a, u} B) (fs : Free {a, u} s) (comm : ∀ q ∈ U, ∀ x, A q (B q x) = B q (A q x))
    (h : ∀ k, IsCompact k → k ⊆ U → Weakly (signs a u) (fun q => A q + ((r q : ℂ) * square u v q) • ContinuousLinearMap.id ℂ W) k Ψ) (h' : ∀ k, IsCompact k → k ⊆ U → Weakly (signs b v) (fun q => B q + ((s q : ℂ) * square u v q) • ContinuousLinearMap.id ℂ W) k Ψ) :
    ∀ k, IsCompact k → k ⊆ U → Left u v r s k Ψ := fun k _ kU I Ic Ik g t => by
  have sup : ∀ a u i : ι, signs a u i ≠ 0 → i ∈ ({a, u} : Set ι) := fun a u i hi => by
    by_contra hn
    have h1 : i ≠ a := fun h => hn (Or.inl h)
    have h2 : i ≠ u := fun h => hn (Or.inr h)
    exact hi (by rw [signs, along_other h1, along_other h2, sub_zero])
  have Jc := isCompact_univ_pi Ic
  have l := left_mult Uo Ic (Ik.trans kU) (sup a u) (sup b v) (r := fun q => (r q : ℂ)) (s := fun q => (s q : ℂ)) cΨ cA cB (Complex.continuous_ofReal.comp_continuousOn cr) (Complex.continuous_ofReal.comp_continuousOn cs)
    fA (fun p q e => by beta_reduce; rw [fr p q e]) fB (fun p q e => by beta_reduce; rw [fs p q e]) (square_nice u v) (square_nice u v) comm (h _ Jc (Ik.trans kU)) (h' _ Jc (Ik.trans kU)) t
  have z : (-2 : ℂ) ≠ 0 := by norm_num
  refine (smul_eq_zero.mp (Eq.trans ?_ l)).resolve_left z
  rw [← integral_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
  beta_reduce
  rw [smul_smul]
  congr 1
  simp only [twice, both]
  rw [signs_sum b v fun i => square₂ u v i i q, signs_sum a u fun i => square₂ u v i i q, signs_sum b v fun i => mult (step g i) q * square₁ u v i q, signs_sum a u fun i => mult (step g i) q * square₁ u v i q]
  simp only [square₁, square₂, along_self, along_other uv, along_other (Ne.symm uv), along_other (Ne.symm av), along_other (Ne.symm au), along_other (Ne.symm bu), along_other (Ne.symm bv)]
  push_cast
  ring
end

section
variable {X : Type*} [Fintype X] [DecidableEq X] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-! ### Part H. Places on a lattice -/

/-- The metric of the place `x`: `-1` for its size, `1` for its field, and nothing for the other places. -/
def metric (x : X) (_ : X × Fin 2 → ℝ) (i j : X × Fin 2) : ℝ := if i = j then signs (x, 0) (x, 1) i else 0

/-- **The potential of the place `x`**: one of its own variables, and the squares of the differences from the fields of its neighbours, with the factor `w` of its size. -/
def pot (nb : X → Finset X) (U : X → ℝ → ℝ → ℝ) (w : ℝ → ℝ) (x : X) (q : X × Fin 2 → ℝ) : ℝ := U x (q (x, 0)) (q (x, 1)) + w (q (x, 0)) * ∑ y ∈ nb x, (q (x, 1) - q (y, 1)) ^ 2

/-- The energy of the content at the place `x`. It depends on the variables of this place. -/
def own (E : X → ℝ → ℝ → W →L[ℂ] W) (x : X) (q : X × Fin 2 → ℝ) : W →L[ℂ] W := E x (q (x, 0)) (q (x, 1))

/-- **The equation without time of the place `x`**, in the weak form. -/
noncomputable def law (nb : X → Finset X) (U : X → ℝ → ℝ → ℝ) (w : ℝ → ℝ) (E : X → ℝ → ℝ → W →L[ℂ] W) (x : X) : Law (X × Fin 2) W :=
  weak (metric x) (fun _ _ => 0) (fun _ _ => 0) (fun _ => 0) (fun _ => 0) (pot nb U w x) (own E x)

/-- **The state solves the equation of the place `x` on `O`** in the usual form, with continuous slopes up to second order:

`K⁻² (- ∂²/∂(a x)² + ∂²/∂(f x)²) Ψ = (U x + w (a x) ∑ (f x - f y)²) Ψ + 2 K⁻¹ E x Ψ`. -/
def SolvesAt (nb : X → Finset X) (U : X → ℝ → ℝ → ℝ) (w : ℝ → ℝ) (E : X → ℝ → ℝ → W →L[ℂ] W) (O : Set (X × Fin 2 → ℝ)) (K : ℝ) (Ψ : (X × Fin 2 → ℝ) → W) (Ψ₁ : X × Fin 2 → (X × Fin 2 → ℝ) → W) (Ψ₂ : X × Fin 2 → X × Fin 2 → (X × Fin 2 → ℝ) → W) (x : X) : Prop :=
  Solves O K (metric x) (fun _ _ => 0) (fun _ _ => 0) (fun _ => 0) (fun _ => 0) (pot nb U w x) (own E x) Ψ Ψ₁ Ψ₂

/-- The potential without the difference from the field of the place `y`. -/
def rest (nb : X → Finset X) (U : X → ℝ → ℝ → ℝ) (w : ℝ → ℝ) (x y : X) (q : X × Fin 2 → ℝ) : ℝ := U x (q (x, 0)) (q (x, 1)) + w (q (x, 0)) * ∑ z ∈ (nb x).erase y, (q (x, 1) - q (z, 1)) ^ 2

omit [Fintype X] in
theorem pot_split {nb : X → Finset X} (U : X → ℝ → ℝ → ℝ) (w : ℝ → ℝ) {x y : X} (h : y ∈ nb x) (q : X × Fin 2 → ℝ) : pot nb U w x q = rest nb U w x y q + w (q (x, 0)) * (q (x, 1) - q (y, 1)) ^ 2 := by
  rw [pot, rest, ← Finset.add_sum_erase _ _ h]
  ring

omit [Fintype X] in
theorem rest_free (nb : X → Finset X) (U : X → ℝ → ℝ → ℝ) (w : ℝ → ℝ) {x y : X} (xy : x ≠ y) : Free {(y, 0), (y, 1)} (rest nb U w x y) := fun p q h => by
  have o : ∀ z ≠ y, ∀ c, p (z, c) = q (z, c) := fun z hz c => h _ (by simp [hz])
  rw [rest, rest, o x xy, o x xy]
  congr 2
  exact Finset.sum_congr rfl fun z hz => by rw [o z (Finset.ne_of_mem_erase hz)]

omit [Fintype X] [DecidableEq X] in
theorem own_free (E : X → ℝ → ℝ → W →L[ℂ] W) {x y : X} (xy : x ≠ y) : Free {(y, 0), (y, 1)} (own E x) := fun p q h => by
  have o : ∀ c, p (x, c) = q (x, c) := fun c => h _ (by simp [xy])
  rw [own, own, o, o]

theorem metric_twice (x : X) (q : X × Fin 2 → ℝ) (f₂ : X × Fin 2 → X × Fin 2 → (X × Fin 2 → ℝ) → ℂ) : ∑ i, ∑ j, (metric x q i j : ℂ) * f₂ i j q = twice (signs (x, 0) (x, 1)) f₂ q := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i (fun j _ h => by simp [metric, Ne.symm h]) fun h => absurd (Finset.mem_univ i) h]
  simp [metric]

theorem turn_law (nb : X → Finset X) (U : X → ℝ → ℝ → ℝ) (w : ℝ → ℝ) (E : X → ℝ → ℝ → W →L[ℂ] W) (x : X) (K : ℝ) (f : (X × Fin 2 → ℝ) → ℂ) (f₁ : X × Fin 2 → (X × Fin 2 → ℝ) → ℂ) (f₂ : X × Fin 2 → X × Fin 2 → (X × Fin 2 → ℝ) → ℂ) (q : X × Fin 2 → ℝ) :
    turn (law nb U w E x) K f f₁ f₂ q = (K : ℂ)⁻¹ ^ 2 * twice (signs (x, 0) (x, 1)) f₂ q - (pot nb U w x q : ℂ) * f q := by
  have m : ∀ i j, (fun p => metric x p i j) = fun _ => if i = j then signs (x, 0) (x, 1) i else 0 := fun i j => rfl
  simp only [turn, law, weak]
  rw [metric_twice]
  simp [m]

/-- The factor in front of the square of the difference, after the equation is multiplied by `K²`. -/
def lead (w : ℝ → ℝ) (K : ℝ) (x : X) (q : X × Fin 2 → ℝ) : ℝ := K ^ 2 * w (q (x, 0))

/-- Everything else on the right side, after the equation is multiplied by `K²`. -/
noncomputable def side (nb : X → Finset X) (U : X → ℝ → ℝ → ℝ) (w : ℝ → ℝ) (E : X → ℝ → ℝ → W →L[ℂ] W) (K : ℝ) (x y : X) (q : X × Fin 2 → ℝ) : W →L[ℂ] W :=
  ((K ^ 2 * rest nb U w x y q : ℝ) : ℂ) • ContinuousLinearMap.id ℂ W + (2 * (K : ℂ)) • own E x q

/-- The equation of the place `x` in the form of Part C. -/
theorem weakly [CompleteSpace W] {nb : X → Finset X} {U : X → ℝ → ℝ → ℝ} {w : ℝ → ℝ} {E : X → ℝ → ℝ → W →L[ℂ] W} {x y : X} (h : y ∈ nb x) {O k : Set (X × Fin 2 → ℝ)} (Oo : IsOpen O) (kc : IsCompact k) (kO : k ⊆ O) {K : ℝ} (K0 : K ≠ 0) {Ψ : (X × Fin 2 → ℝ) → W}
    (cΨ : ContinuousOn Ψ O) (cV : ContinuousOn (pot nb U w x) O) (cE : ContinuousOn (own E x) O) (o : Obeys (law nb U w E x) K k Ψ) :
    Weakly (signs (x, 0) (x, 1)) (fun q => side nb U w E K x y q + ((lead w K x q : ℂ) * square (x, 1) (y, 1) q) • ContinuousLinearMap.id ℂ W) k Ψ := fun f f₁ f₂ t => by
  have K0' : (K : ℂ) ≠ 0 := by exact_mod_cast K0
  have e := o f f₁ f₂ t
  simp only [turn_law] at e
  have cV' : ContinuousOn (fun q => (pot nb U w x q : ℂ)) O := Complex.continuous_ofReal.comp_continuousOn cV
  have cf := t.cont.continuousOn (s := O)
  have i1 : Integrable fun q => twice (signs (x, 0) (x, 1)) f₂ q • Ψ q := small Oo kc kO ((twice_cont t _).continuousOn.smul cΨ) fun q hq => by rw [twice_zero t _ hq, zero_smul]
  have i2 : Integrable fun q => ((pot nb U w x q : ℂ) * f q) • Ψ q := small Oo kc kO ((cV'.mul cf).smul cΨ) fun q hq => by rw [t.zero q hq, mul_zero, zero_smul]
  have i3 : Integrable fun q => f q • own E x q (Ψ q) := small Oo kc kO (cf.smul (cE.clm_apply cΨ)) fun q hq => by rw [t.zero q hq, zero_smul]
  have e1 : ∫ q, ((K : ℂ)⁻¹ ^ 2 * twice (signs (x, 0) (x, 1)) f₂ q - (pot nb U w x q : ℂ) * f q) • Ψ q = (K : ℂ)⁻¹ ^ 2 • (∫ q, twice (signs (x, 0) (x, 1)) f₂ q • Ψ q) - ∫ q, ((pot nb U w x q : ℂ) * f q) • Ψ q := by
    have j1 : Integrable fun q => (K : ℂ)⁻¹ ^ 2 • twice (signs (x, 0) (x, 1)) f₂ q • Ψ q := i1.smul _
    rw [← integral_smul, ← integral_sub j1 i2]
    exact integral_congr_ae (Filter.Eventually.of_forall fun q => by simp only [sub_smul, mul_smul])
  have e2 : ∫ q, f q • (side nb U w E K x y q + ((lead w K x q : ℂ) * square (x, 1) (y, 1) q) • ContinuousLinearMap.id ℂ W) (Ψ q) = (K : ℂ) ^ 2 • (∫ q, ((pot nb U w x q : ℂ) * f q) • Ψ q) + (2 * (K : ℂ)) • ∫ q, f q • own E x q (Ψ q) := by
    have j2 : Integrable fun q => (K : ℂ) ^ 2 • ((pot nb U w x q : ℂ) * f q) • Ψ q := i2.smul _
    have j3 : Integrable fun q => (2 * (K : ℂ)) • f q • own E x q (Ψ q) := i3.smul _
    rw [← integral_smul, ← integral_smul, ← integral_add j2 j3]
    refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
    simp only [side, lead, square, pot_split U w h, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply]
    push_cast
    module
  have e3 : (law nb U w E x).energy = own E x := rfl
  rw [e1, e3, sub_eq_iff_eq_add] at e
  have e' := congrArg (fun z => (K : ℂ) ^ 2 • z) e
  simp only [smul_add, smul_smul] at e'
  have c1 : (K : ℂ) ^ 2 * (K : ℂ)⁻¹ ^ 2 = 1 := by field_simp
  have c2 : (K : ℂ) ^ 2 * (2 * (K : ℂ)⁻¹) = 2 * K := by field_simp
  rw [c1, c2, one_smul, add_comm] at e'
  rw [e2, e']

/-- **Where the argument reaches.** The state is zero at each point of `O` with different fields and different factors, if the slanted line from the point with equal fields to this point is in `O`. -/
def Reached (w : ℝ → ℝ) (O : Set (X × Fin 2 → ℝ)) (Ψ : (X × Fin 2 → ℝ) → W) (x y : X) : Prop :=
  ∀ q ∈ O, q (x, 1) ≠ q (y, 1) → w (q (x, 0)) ≠ w (q (y, 0)) → segment ℝ (meet (x, 1) (y, 1) (w (q (x, 0))) (w (q (y, 0))) q) q ⊆ O → Ψ q = 0

omit [Fintype X] in
theorem meet_lead {K : ℝ} (K0 : K ≠ 0) (w : ℝ → ℝ) (x y : X) (q : X × Fin 2 → ℝ) : meet (x, 1) (y, 1) (lead w K x q) (lead w K y q) q = meet (x, 1) (y, 1) (w (q (x, 0))) (w (q (y, 0))) q := by
  have K2 : K ^ 2 ≠ 0 := pow_ne_zero 2 K0
  simp only [meet, lead, ← mul_sub, smul_add, smul_smul]
  have e : ∀ a b c : ℝ, a / (K ^ 2 * b) * (K ^ 2 * c) = a / b * c := fun a b c => by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_left_comm, mul_div_mul_left _ _ K2]
  rw [e, e]

/-- The two equations, asked only where the state is not zero, are enough. -/
theorem core [CompleteSpace W] {nb : X → Finset X} {U : X → ℝ → ℝ → ℝ} {w : ℝ → ℝ} {E : X → ℝ → ℝ → W →L[ℂ] W} {x y : X} (xy : x ≠ y) (hy : y ∈ nb x) (hx : x ∈ nb y) {O : Set (X × Fin 2 → ℝ)} (Oo : IsOpen O) {K : ℝ} (K0 : K ≠ 0) {Ψ : (X × Fin 2 → ℝ) → W} (cΨ : ContinuousOn Ψ O)
    (cE : ∀ z, Continuous fun p : ℝ × ℝ => E z p.1 p.2) (comm : ∀ a f a' f' v, E x a f (E y a' f' v) = E y a' f' (E x a f v))
    (cV : ContinuousOn (pot nb U w x) (O ∩ {q | Ψ q ≠ 0})) (cV' : ContinuousOn (pot nb U w y) (O ∩ {q | Ψ q ≠ 0})) (cw : ContinuousOn (fun q : X × Fin 2 → ℝ => w (q (x, 0))) (O ∩ {q | Ψ q ≠ 0})) (cw' : ContinuousOn (fun q : X × Fin 2 → ℝ => w (q (y, 0))) (O ∩ {q | Ψ q ≠ 0}))
    (o : ∀ k, IsCompact k → k ⊆ O ∩ {q | Ψ q ≠ 0} → Obeys (law nb U w E x) K k Ψ) (o' : ∀ k, IsCompact k → k ⊆ O ∩ {q | Ψ q ≠ 0} → Obeys (law nb U w E y) K k Ψ) : Reached w O Ψ x y := fun q _ apart differ inside => by
  obtain ⟨O', hO'⟩ : ∃ O', O' = O ∩ {q | Ψ q ≠ 0} := ⟨_, rfl⟩
  rw [← hO'] at cV cV' cw cw' o o'
  have Oo' : IsOpen O' := hO' ▸ cΨ.isOpen_inter_preimage Oo isOpen_ne
  have cΨ' : ContinuousOn Ψ O' := cΨ.mono (hO' ▸ inter_subset_left)
  have yx : y ≠ x := Ne.symm xy
  have cO : ∀ z, Continuous (own E z) := fun z => (cE z).comp (by fun_prop : Continuous fun q : X × Fin 2 → ℝ => (q (z, 0), q (z, 1)))
  have cl : ContinuousOn (lead w K x) O' := continuousOn_const.mul cw
  have cl' : ContinuousOn (lead w K y) O' := continuousOn_const.mul cw'
  have cr : ∀ {x y : X}, y ∈ nb x → ContinuousOn (pot nb U w x) O' → ContinuousOn (fun q : X × Fin 2 → ℝ => w (q (x, 0))) O' → ContinuousOn (side nb U w E K x y) O' := fun {x y} h cV cw => by
    have e : rest nb U w x y = fun q => pot nb U w x q - w (q (x, 0)) * (q (x, 1) - q (y, 1)) ^ 2 := funext fun q => by rw [pot_split U w h, add_sub_cancel_right]
    have c : ContinuousOn (rest nb U w x y) O' := by rw [e]; exact cV.sub (cw.mul (by fun_prop))
    exact ((Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul c)).smul continuousOn_const).add (continuousOn_const.smul (cO x).continuousOn)
  have fl : ∀ {x y : X}, x ≠ y → Free {(y, 0), (y, 1)} (lead w K x) := fun h p q e => by rw [lead, lead, e _ (by simp [h])]
  have fl' : ∀ z, Free {(x, 1), (y, 1)} (lead w K z) := fun z p q e => by rw [lead, lead, e _ (by simp)]
  have fs : ∀ {x y : X}, x ≠ y → Free {(y, 0), (y, 1)} (side nb U w E K x y) := fun h p q e => by rw [side, side, rest_free nb U w h p q e, own_free E h p q e]
  have cc : ∀ q ∈ O', ∀ v, side nb U w E K x y q (side nb U w E K y x q v) = side nb U w E K y x q (side nb U w E K x y q v) := fun q _ v => by
    simp only [side, own, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, map_add, map_smul, comm]
    module
  have sym : square (y, 1) (x, 1) = square (x, (1 : Fin 2)) (y, 1) := funext fun q => by
    rw [square, square]
    congr 1
    ring
  have L := left_pair (a := (x, 0)) (u := (x, 1)) (b := (y, 0)) (v := (y, 1)) (by simp [xy]) (by simp) (by simp) (by simp) (by simp) Oo' cΨ' (cr hy cV cw) (cr hx cV' cw') cl cl' (fs xy) (fl xy) (fs yx) (fl yx) cc
    (fun k kc kO => weakly hy Oo' kc kO K0 cΨ' cV (cO x).continuousOn (o k kc kO)) fun k kc kO => by
      have := weakly hx Oo' kc kO K0 cΨ' cV' (cO y).continuousOn (o' k kc kO)
      rwa [sym] at this
  rw [hO'] at cl cl' L
  refine line_zero (u := (x, 1)) (v := (y, 1)) (by simp [xy]) Oo cΨ cl cl' (fl' x) (fl' y) L apart (fun h => differ (mul_left_cancel₀ (pow_ne_zero 2 K0) h)) ?_
  rwa [meet_lead K0]

omit [Fintype X] in
/-- Where the potential of `x` is continuous, the factor of the size is continuous too. -/
theorem factor_cont {nb : X → Finset X} {U : X → ℝ → ℝ → ℝ} {w : ℝ → ℝ} {x y : X} (xy : x ≠ y) (hy : y ∈ nb x) {O : Set (X × Fin 2 → ℝ)} (Oo : IsOpen O) (cV : ContinuousOn (pot nb U w x) O) : ContinuousOn (fun q : X × Fin 2 → ℝ => w (q (x, 0))) O := fun q hq => by
  refine ContinuousAt.continuousWithinAt ?_
  have go : ∀ t : ℝ, Continuous fun p : X × Fin 2 → ℝ => p + t • along (y, 1) := fun t => by fun_prop
  have small : ∀ᶠ t : ℝ in 𝓝 0, q + t • along (y, 1) ∈ O ∧ q + (-t) • along (y, 1) ∈ O := by
    have a : Filter.Tendsto (fun t : ℝ => q + t • along (y, (1 : Fin 2))) (𝓝 0) (𝓝 q) := by simpa using (by fun_prop : Continuous fun t : ℝ => q + t • along (y, (1 : Fin 2))).tendsto 0
    have b : Filter.Tendsto (fun t : ℝ => q + (-t) • along (y, (1 : Fin 2))) (𝓝 0) (𝓝 q) := by simpa using (by fun_prop : Continuous fun t : ℝ => q + (-t) • along (y, (1 : Fin 2))).tendsto 0
    exact (a.eventually_mem (Oo.mem_nhds hq)).and (b.eventually_mem (Oo.mem_nhds hq))
  obtain ⟨t, ⟨h1, h2⟩, t0⟩ := ((small.filter_mono (nhdsWithin_le_nhds (s := {0}ᶜ))).and self_mem_nhdsWithin).exists
  have t0 : t ≠ 0 := t0
  have at_ : ∀ t : ℝ, q + t • along (y, 1) ∈ O → ContinuousAt (fun p => pot nb U w x (p + t • along (y, 1))) q := fun t ht => (cV.continuousAt (Oo.mem_nhds ht)).comp (f := fun p : X × Fin 2 → ℝ => p + t • along (y, 1)) (go t).continuousAt
  have e : (fun q : X × Fin 2 → ℝ => w (q (x, 0))) = fun p => (pot nb U w x (p + t • along (y, 1)) + pot nb U w x (p + (-t) • along (y, 1)) - 2 * pot nb U w x p) / (2 * t ^ 2) := funext fun p => by
    have off : ∀ t : ℝ, ∀ z ≠ y, ∀ c, (p + t • along (y, (1 : Fin 2)) : X × Fin 2 → ℝ) (z, c) = p (z, c) := fun t z hz c => by simp [along_other (show (z, c) ≠ (y, (1 : Fin 2)) by simp [hz])]
    have at' : ∀ t : ℝ, (p + t • along (y, (1 : Fin 2)) : X × Fin 2 → ℝ) (y, 1) = p (y, 1) + t := fun t => by simp [along_self]
    have rs : ∀ t : ℝ, rest nb U w x y (p + t • along (y, 1)) = rest nb U w x y p := fun t => rest_free nb U w xy _ _ fun i hi => by
      have : i ≠ (y, 1) := fun h => hi (Or.inr h)
      simp [along_other this]
    rw [pot_split U w hy, pot_split U w hy, pot_split U w hy, rs, rs, off t x xy, off t x xy, off (-t) x xy, off (-t) x xy, at', at']
    field_simp
    ring
  rw [e]
  exact (((at_ t h1).add (at_ (-t) h2)).sub (continuousAt_const.mul (cV.continuousAt (Oo.mem_nhds hq)))).div_const _

/-- Where the state is not zero, the usual equation makes the potential continuous. -/
theorem pot_cont {nb : X → Finset X} {U : X → ℝ → ℝ → ℝ} {w : ℝ → ℝ} {E : X → ℝ → ℝ → W →L[ℂ] W} {O : Set (X × Fin 2 → ℝ)} {K : ℝ} (z : X) (cE : Continuous (own E z))
    {Ψ : (X × Fin 2 → ℝ) → W} {Ψ₁ : X × Fin 2 → (X × Fin 2 → ℝ) → W} {Ψ₂ : X × Fin 2 → X × Fin 2 → (X × Fin 2 → ℝ) → W} (s : SolvesAt nb U w E O K Ψ Ψ₁ Ψ₂ z) : ContinuousOn (pot nb U w z) (O ∩ {q | Ψ q ≠ 0}) := by
  have sub : O ∩ {q | Ψ q ≠ 0} ⊆ O := inter_subset_left
  obtain ⟨g, hg⟩ : ∃ g : X × Fin 2 → X × Fin 2 → ℂ, ∀ q i j, (metric z q i j : ℂ) = g i j := ⟨fun i j => (metric z 0 i j : ℂ), fun _ _ _ => rfl⟩
  have e : ∀ q ∈ O, (K : ℂ)⁻¹ ^ 2 • ∑ i, ∑ j, g i j • Ψ₂ i j q - (2 * (K : ℂ)⁻¹) • own E z q (Ψ q) = (pot nb U w z q : ℂ) • Ψ q := fun q hq => by
    have := s.equation q hq
    simp only [hg, Complex.ofReal_zero, zero_smul, Finset.sum_const_zero, smul_zero, mul_zero, add_zero] at this
    rw [this, add_sub_cancel_right]
  have cS : ContinuousOn (fun q => ∑ i, ∑ j, g i j • Ψ₂ i j q) O := continuousOn_finset_sum _ fun i _ => continuousOn_finset_sum _ fun j _ => (s.cont₂ i j).const_smul (g i j)
  have cR : ContinuousOn (fun q => (pot nb U w z q : ℂ) • Ψ q) O := ((cS.const_smul ((K : ℂ)⁻¹ ^ 2)).sub ((cE.continuousOn.clm_apply s.cont).const_smul (2 * (K : ℂ)⁻¹))).congr fun q hq => (e q hq).symm
  have cΨ := s.cont.mono sub
  have c : ContinuousOn (fun q => (⟪Ψ q, (pot nb U w z q : ℂ) • Ψ q⟫_ℂ / ⟪Ψ q, Ψ q⟫_ℂ).re) (O ∩ {q | Ψ q ≠ 0}) :=
    Complex.continuous_re.comp_continuousOn ((cΨ.inner (𝕜 := ℂ) (cR.mono sub)).div (cΨ.inner (𝕜 := ℂ) cΨ) fun q hq => inner_self_ne_zero.mpr hq.2)
  refine c.congr fun q hq => ?_
  beta_reduce
  rw [inner_smul_right, mul_div_cancel_right₀ _ (inner_self_ne_zero.mpr hq.2), Complex.ofReal_re]

/-- The usual equation of a place gives the weak one where the potential is continuous. -/
theorem solved_obeys [CompleteSpace W] {nb : X → Finset X} {U : X → ℝ → ℝ → ℝ} {w : ℝ → ℝ} {E : X → ℝ → ℝ → W →L[ℂ] W} {O O' : Set (X × Fin 2 → ℝ)} (Oo' : IsOpen O') (sub : O' ⊆ O) {K : ℝ} (z : X) (cE : Continuous (own E z)) (cV : ContinuousOn (pot nb U w z) O')
    {Ψ : (X × Fin 2 → ℝ) → W} {Ψ₁ : X × Fin 2 → (X × Fin 2 → ℝ) → W} {Ψ₂ : X × Fin 2 → X × Fin 2 → (X × Fin 2 → ℝ) → W} (s : SolvesAt nb U w E O K Ψ Ψ₁ Ψ₂ z) {k : Set (X × Fin 2 → ℝ)} (kc : IsCompact k) (kO : k ⊆ O') : Obeys (law nb U w E z) K k Ψ := by
  have cm : ∀ i j, ContDiffOn ℝ 2 (fun q => metric z q i j) O' := fun i j => by unfold metric; exact contDiffOn_const
  have fit : Fit O' (metric z) (fun _ _ => 0) (fun _ _ => 0) (fun _ => 0) (fun _ => 0) (pot nb U w z) (own E z) :=
    { metric := cm
      even := fun q _ i j => by
        by_cases h : i = j
        · rw [h]
        · rw [metric, metric, if_neg h, if_neg (Ne.symm h)]
      shift := fun i => contDiffOn_const
      single := fun i => contDiffOn_const
      rest := continuousOn_const
      loss := continuousOn_const
      V := cV
      energy := cE.continuousOn }
  have s' : SolvesAt nb U w E O' K Ψ Ψ₁ Ψ₂ z :=
    { cont := s.cont.mono sub
      cont₁ := fun i => (s.cont₁ i).mono sub
      cont₂ := fun i j => (s.cont₂ i j).mono sub
      slope := fun i q hq => s.slope i q (sub hq)
      slope₁ := fun i j q hq => s.slope₁ i j q (sub hq)
      equation := fun q hq => s.equation q (sub hq) }
  exact strong_weak Oo' kc kO fit s'

omit [Fintype X] [DecidableEq X] [InnerProductSpace ℂ W] in
/-- A state that is zero along a line next to a point is zero at the point. -/
theorem path_zero {O : Set (X × Fin 2 → ℝ)} (Oo : IsOpen O) {Ψ : (X × Fin 2 → ℝ) → W} (cΨ : ContinuousOn Ψ O) {q : X × Fin 2 → ℝ} (hq : q ∈ O) (e : X × Fin 2 → ℝ) (z : ∀ᶠ t : ℝ in 𝓝[≠] 0, Ψ (q + t • e) = 0) : Ψ q = 0 := by
  have a : Filter.Tendsto (fun t : ℝ => q + t • e) (𝓝[≠] 0) (𝓝 q) := by
    have : Filter.Tendsto (fun t : ℝ => q + t • e) (𝓝 0) (𝓝 q) := by simpa using (by fun_prop : Continuous fun t : ℝ => q + t • e).tendsto 0
    exact this.mono_left nhdsWithin_le_nhds
  exact tendsto_nhds_unique ((cΨ.continuousAt (Oo.mem_nhds hq)).tendsto.comp a) (tendsto_const_nhds.congr' (z.mono fun t ht => ht.symm))

/-- Close to zero, but not at zero, `c + t` is not zero. -/
theorem soon (c : ℝ) : ∀ᶠ t : ℝ in 𝓝[≠] 0, c + t ≠ 0 := by
  by_cases h : c = 0
  · filter_upwards [self_mem_nhdsWithin] with t ht
    rw [h, zero_add]
    exact ht
  · have : ∀ᶠ t : ℝ in 𝓝 0, c + t ≠ 0 := (by fun_prop : Continuous fun t : ℝ => c + t).continuousAt.eventually_ne (by rwa [add_zero])
    exact this.filter_mono nhdsWithin_le_nhds

/-- The set does not limit the fields of `x` and `y`: with a point it contains every point that differs from it only in these two fields. -/
def Wide (O : Set (X × Fin 2 → ℝ)) (x y : X) : Prop := ∀ q ∈ O, ∀ p : X × Fin 2 → ℝ, (∀ i, i ≠ (x, 1) → i ≠ (y, 1) → p i = q i) → p ∈ O

omit [Fintype X] [InnerProductSpace ℂ W] in
/-- If the set does not limit the two fields and no two sizes have the same factor, the state is zero in the whole set. -/
theorem wide_zero {w : ℝ → ℝ} (inj : Injective w) {x y : X} (xy : x ≠ y) {O : Set (X × Fin 2 → ℝ)} (Oo : IsOpen O) (wide : Wide O x y) {Ψ : (X × Fin 2 → ℝ) → W} (cΨ : ContinuousOn Ψ O) (r : Reached w O Ψ x y) : ∀ q ∈ O, Ψ q = 0 := fun q hq => by
  refine path_zero Oo cΨ hq (along (x, 0) + along (x, 1)) ?_
  have stay : ∀ᶠ t : ℝ in 𝓝[≠] 0, q + t • (along (x, 0) + along (x, 1)) ∈ O := by
    have : Filter.Tendsto (fun t : ℝ => q + t • (along (x, (0 : Fin 2)) + along (x, 1))) (𝓝 0) (𝓝 q) := by simpa using (by fun_prop : Continuous fun t : ℝ => q + t • (along (x, (0 : Fin 2)) + along (x, 1))).tendsto 0
    exact (this.eventually_mem (Oo.mem_nhds hq)).filter_mono nhdsWithin_le_nhds
  filter_upwards [stay, soon (q (x, 0) - q (y, 0)), soon (q (x, 1) - q (y, 1))] with t ht h0 h1
  have yx : y ≠ x := Ne.symm xy
  have v : ∀ c : Fin 2, (q + t • (along (x, (0 : Fin 2)) + along (x, 1)) : X × Fin 2 → ℝ) (x, c) = q (x, c) + t := fun c => by
    fin_cases c <;> simp [along]
  have v' : ∀ c : Fin 2, (q + t • (along (x, (0 : Fin 2)) + along (x, 1)) : X × Fin 2 → ℝ) (y, c) = q (y, c) := fun c => by simp [along, yx]
  refine r _ ht (fun h => h1 ?_) (fun h => h0 ?_) fun p hp => wide _ ht p fun i i1 i2 => ?_
  · rw [v, v'] at h; linarith
  · have := inj h; rw [v, v'] at this; linarith
  · rw [segment_eq_image'] at hp
    obtain ⟨θ, _, rfl⟩ := hp
    simp [meet, along_other i1, along_other i2]

omit [InnerProductSpace ℂ W] in
/-- Close to a point with equal fields and different factors, the state is zero. -/
theorem close_zero {w : ℝ → ℝ} (cw : Continuous w) {x y : X} (xy : x ≠ y) {O : Set (X × Fin 2 → ℝ)} (Oo : IsOpen O) {Ψ : (X × Fin 2 → ℝ) → W} (cΨ : ContinuousOn Ψ O) (r : Reached w O Ψ x y) {c : X × Fin 2 → ℝ} (hc : c ∈ O) (same : c (x, 1) = c (y, 1)) (differ : w (c (x, 0)) ≠ w (c (y, 0))) : ∀ᶠ q in 𝓝 c, Ψ q = 0 := by
  obtain ⟨ε, ε0, hε⟩ := Metric.isOpen_iff.mp Oo c hc
  have cx : Continuous fun q : X × Fin 2 → ℝ => w (q (x, 0)) := cw.comp (continuous_apply _)
  have cy : Continuous fun q : X × Fin 2 → ℝ => w (q (y, 0)) := cw.comp (continuous_apply _)
  have n0 : w (c (y, 0)) - w (c (x, 0)) ≠ 0 := sub_ne_zero.mpr (Ne.symm differ)
  have cm : ContinuousAt (fun q : X × Fin 2 → ℝ => meet (x, 1) (y, 1) (w (q (x, 0))) (w (q (y, 0))) q) c := by
    have c1 : Continuous fun q : X × Fin 2 → ℝ => q (x, 1) - q (y, 1) := by fun_prop
    have c2 : Continuous fun q : X × Fin 2 → ℝ => w (q (y, 0)) • (along (x, (1 : Fin 2)) : X × Fin 2 → ℝ) + w (q (x, 0)) • along (y, 1) := (cy.smul continuous_const).add (cx.smul continuous_const)
    exact continuousAt_id.sub ((c1.continuousAt.div (cy.sub cx).continuousAt n0).smul c2.continuousAt)
  have m0 : meet (x, 1) (y, 1) (w (c (x, 0))) (w (c (y, 0))) c = c := by rw [meet, same, sub_self, zero_div, zero_smul, sub_zero]
  have e1 : ∀ᶠ q in 𝓝 c, meet (x, 1) (y, 1) (w (q (x, 0))) (w (q (y, 0))) q ∈ Metric.ball c ε := cm.eventually_mem (by rw [m0]; exact Metric.ball_mem_nhds c ε0)
  have e2 : ∀ᶠ q in 𝓝 c, w (q (y, 0)) - w (q (x, 0)) ≠ 0 := (cy.sub cx).continuousAt.eventually_ne n0
  have e3 : ∀ᶠ q in 𝓝 c, q ∈ Metric.ball c ε := Metric.ball_mem_nhds c ε0
  have all : ∀ᶠ q in 𝓝 c, q (x, 1) ≠ q (y, 1) → Ψ q = 0 := by
    filter_upwards [e1, e2, e3] with q h1 h2 h3 h
    exact r q (hε h3) h (fun h' => h2 (by rw [h', sub_self])) (((convex_ball c ε).segment_subset h1 h3).trans hε)
  filter_upwards [all.eventually_nhds, e3] with q hq h3
  refine path_zero Oo cΨ (hε h3) (along (x, 1)) ?_
  have a : Filter.Tendsto (fun t : ℝ => q + t • along (x, (1 : Fin 2))) (𝓝 0) (𝓝 q) := by simpa using (by fun_prop : Continuous fun t : ℝ => q + t • along (x, (1 : Fin 2))).tendsto 0
  filter_upwards [(a.eventually hq).filter_mono nhdsWithin_le_nhds, soon (q (x, 1) - q (y, 1))] with t ht h1
  refine ht fun h => h1 ?_
  simp [along, Ne.symm xy] at h
  linarith

/-- **The usual form.** Let `Ψ` solve the equations of two neighbours `x` and `y` on the open set `O`. Then it is zero at every point the slanted lines reach inside `O`. Nothing is asked of the potentials `U` and of the factor `w`, not even that they are continuous. -/
theorem solved_reached [CompleteSpace W] {nb : X → Finset X} {U : X → ℝ → ℝ → ℝ} {w : ℝ → ℝ} {E : X → ℝ → ℝ → W →L[ℂ] W} {x y : X} (xy : x ≠ y) (hy : y ∈ nb x) (hx : x ∈ nb y) {O : Set (X × Fin 2 → ℝ)} (Oo : IsOpen O) {K : ℝ} (K0 : K ≠ 0)
    (cE : ∀ z, Continuous fun p : ℝ × ℝ => E z p.1 p.2) (comm : ∀ a f a' f' v, E x a f (E y a' f' v) = E y a' f' (E x a f v))
    {Ψ : (X × Fin 2 → ℝ) → W} {Ψ₁ : X × Fin 2 → (X × Fin 2 → ℝ) → W} {Ψ₂ : X × Fin 2 → X × Fin 2 → (X × Fin 2 → ℝ) → W} (s : SolvesAt nb U w E O K Ψ Ψ₁ Ψ₂ x) (s' : SolvesAt nb U w E O K Ψ Ψ₁ Ψ₂ y) : Reached w O Ψ x y := by
  have Oo' : IsOpen (O ∩ {q | Ψ q ≠ 0}) := s.cont.isOpen_inter_preimage Oo isOpen_ne
  have cO : ∀ z, Continuous (own E z) := fun z => (cE z).comp (by fun_prop : Continuous fun q : X × Fin 2 → ℝ => (q (z, 0), q (z, 1)))
  exact core xy hy hx Oo K0 s.cont cE comm (pot_cont x (cO x) s) (pot_cont y (cO y) s') (factor_cont xy hy Oo' (pot_cont x (cO x) s)) (factor_cont (Ne.symm xy) hx Oo' (pot_cont y (cO y) s'))
    (fun _ kc kO => solved_obeys Oo' inter_subset_left x (cO x) (pot_cont x (cO x) s) s kc kO) fun _ kc kO => solved_obeys Oo' inter_subset_left y (cO y) (pot_cont y (cO y) s') s' kc kO

/-- **The weak form.** The same for a state that is only continuous and obeys the two equations in the weak form in every compact part of `O`. Here `U` and `w` are continuous, so that the sums in the weak form make sense. -/
theorem obeyed_reached [CompleteSpace W] {nb : X → Finset X} {U : X → ℝ → ℝ → ℝ} {w : ℝ → ℝ} {E : X → ℝ → ℝ → W →L[ℂ] W} {x y : X} (xy : x ≠ y) (hy : y ∈ nb x) (hx : x ∈ nb y) {O : Set (X × Fin 2 → ℝ)} (Oo : IsOpen O) {K : ℝ} (K0 : K ≠ 0)
    (cU : ∀ z, Continuous fun p : ℝ × ℝ => U z p.1 p.2) (cw : Continuous w) (cE : ∀ z, Continuous fun p : ℝ × ℝ => E z p.1 p.2) (comm : ∀ a f a' f' v, E x a f (E y a' f' v) = E y a' f' (E x a f v))
    {Ψ : (X × Fin 2 → ℝ) → W} (cΨ : ContinuousOn Ψ O) (o : ∀ k, IsCompact k → k ⊆ O → Obeys (law nb U w E x) K k Ψ) (o' : ∀ k, IsCompact k → k ⊆ O → Obeys (law nb U w E y) K k Ψ) : Reached w O Ψ x y := by
  have cV : ∀ z, Continuous (pot nb U w z) := fun z => ((cU z).comp (by fun_prop : Continuous fun q : X × Fin 2 → ℝ => (q (z, 0), q (z, 1)))).add ((cw.comp (continuous_apply _)).mul (by fun_prop))
  have cw' : ∀ z, Continuous fun q : X × Fin 2 → ℝ => w (q (z, 0)) := fun z => cw.comp (continuous_apply _)
  exact core xy hy hx Oo K0 cΨ cE comm (cV x).continuousOn (cV y).continuousOn (cw' x).continuousOn (cw' y).continuousOn (fun k kc kO => o k kc (kO.trans inter_subset_left)) fun k kc kO => o' k kc (kO.trans inter_subset_left)

/-! ### Part I. The main theorems -/

/-- **Two neighbours that act on each other have no joint state.** Let `Ψ` have continuous slopes up to second order and solve the equations without time of two neighbours `x` and `y`. Let no two sizes have the same factor `w`. Then `Ψ` is zero. The potentials `U` of the single places can be any functions, and nothing is asked of the other places. The energies of the content are continuous, and those of `x` and `y` commute. `O` is an open set that does not limit the fields of `x` and `y`, for example everything. -/
theorem no_joint [CompleteSpace W] {nb : X → Finset X} {U : X → ℝ → ℝ → ℝ} {w : ℝ → ℝ} (inj : Injective w) {E : X → ℝ → ℝ → W →L[ℂ] W} {x y : X} (xy : x ≠ y) (hy : y ∈ nb x) (hx : x ∈ nb y) {O : Set (X × Fin 2 → ℝ)} (Oo : IsOpen O) (wide : Wide O x y) {K : ℝ} (K0 : K ≠ 0)
    (cE : ∀ z, Continuous fun p : ℝ × ℝ => E z p.1 p.2) (comm : ∀ a f a' f' v, E x a f (E y a' f' v) = E y a' f' (E x a f v))
    {Ψ : (X × Fin 2 → ℝ) → W} {Ψ₁ : X × Fin 2 → (X × Fin 2 → ℝ) → W} {Ψ₂ : X × Fin 2 → X × Fin 2 → (X × Fin 2 → ℝ) → W} (s : SolvesAt nb U w E O K Ψ Ψ₁ Ψ₂ x) (s' : SolvesAt nb U w E O K Ψ Ψ₁ Ψ₂ y) : ∀ q ∈ O, Ψ q = 0 :=
  wide_zero inj xy Oo wide s.cont (solved_reached xy hy hx Oo K0 cE comm s s')

/-- **No joint state in the weak form either.** Here `Ψ` is only continuous and obeys the two equations in the sense of `Anylaw.Obeys` in every compact part of `O`. -/
theorem no_joint_weak [CompleteSpace W] {nb : X → Finset X} {U : X → ℝ → ℝ → ℝ} {w : ℝ → ℝ} (inj : Injective w) {E : X → ℝ → ℝ → W →L[ℂ] W} {x y : X} (xy : x ≠ y) (hy : y ∈ nb x) (hx : x ∈ nb y) {O : Set (X × Fin 2 → ℝ)} (Oo : IsOpen O) (wide : Wide O x y) {K : ℝ} (K0 : K ≠ 0)
    (cU : ∀ z, Continuous fun p : ℝ × ℝ => U z p.1 p.2) (cw : Continuous w) (cE : ∀ z, Continuous fun p : ℝ × ℝ => E z p.1 p.2) (comm : ∀ a f a' f' v, E x a f (E y a' f' v) = E y a' f' (E x a f v))
    {Ψ : (X × Fin 2 → ℝ) → W} (cΨ : ContinuousOn Ψ O) (o : ∀ k, IsCompact k → k ⊆ O → Obeys (law nb U w E x) K k Ψ) (o' : ∀ k, IsCompact k → k ⊆ O → Obeys (law nb U w E y) K k Ψ) : ∀ q ∈ O, Ψ q = 0 :=
  wide_zero inj xy Oo wide cΨ (obeyed_reached xy hy hx Oo K0 cU cw cE comm cΨ o o')

/-- The factor of relativity is different for different sizes. -/
theorem factor_injective : Injective fun a : ℝ => Real.exp (4 * a) := fun a b h => by
  have := Real.exp_injective h
  linarith

/-- **With the factor of relativity `exp (4 a)`.** If a lattice has at least one pair of neighbours, no state other than zero solves the equations without time of all places. -/
theorem no_joint_gravity [CompleteSpace W] {nb : X → Finset X} (even : ∀ x y, y ∈ nb x → x ∈ nb y) (self : ∀ x, x ∉ nb x) (pair : ∃ x y, y ∈ nb x) (U : X → ℝ → ℝ → ℝ) (E : X → ℝ → ℝ → W →L[ℂ] W) {K : ℝ} (K0 : K ≠ 0)
    (cE : ∀ z, Continuous fun p : ℝ × ℝ => E z p.1 p.2) (comm : ∀ x y, x ≠ y → ∀ a f a' f' v, E x a f (E y a' f' v) = E y a' f' (E x a f v))
    {Ψ : (X × Fin 2 → ℝ) → W} {Ψ₁ : X × Fin 2 → (X × Fin 2 → ℝ) → W} {Ψ₂ : X × Fin 2 → X × Fin 2 → (X × Fin 2 → ℝ) → W} (s : ∀ x, SolvesAt nb U (fun a => Real.exp (4 * a)) E univ K Ψ Ψ₁ Ψ₂ x) : Ψ = 0 := by
  obtain ⟨x, y, h⟩ := pair
  have xy : x ≠ y := fun e => self x (by rw [← e] at h; exact h)
  exact funext fun q => no_joint factor_injective xy h (even x y h) isOpen_univ (fun _ _ _ _ => mem_univ _) K0 cE (comm x y xy) (s x) (s y) q (mem_univ q)

/-- **With the factor of relativity, in the weak form.** -/
theorem no_joint_gravity_weak [CompleteSpace W] {nb : X → Finset X} (even : ∀ x y, y ∈ nb x → x ∈ nb y) (self : ∀ x, x ∉ nb x) (pair : ∃ x y, y ∈ nb x) {U : X → ℝ → ℝ → ℝ} (cU : ∀ z, Continuous fun p : ℝ × ℝ => U z p.1 p.2) (E : X → ℝ → ℝ → W →L[ℂ] W) {K : ℝ} (K0 : K ≠ 0)
    (cE : ∀ z, Continuous fun p : ℝ × ℝ => E z p.1 p.2) (comm : ∀ x y, x ≠ y → ∀ a f a' f' v, E x a f (E y a' f' v) = E y a' f' (E x a f v))
    {Ψ : (X × Fin 2 → ℝ) → W} (cΨ : Continuous Ψ) (o : ∀ x k, IsCompact k → Obeys (law nb U (fun a => Real.exp (4 * a)) E x) K k Ψ) : Ψ = 0 := by
  obtain ⟨x, y, h⟩ := pair
  have xy : x ≠ y := fun e => self x (by rw [← e] at h; exact h)
  exact funext fun q => no_joint_weak factor_injective xy h (even x y h) isOpen_univ (fun _ _ _ _ => mem_univ _) K0 cU (by fun_prop) cE (comm x y xy) cΨ.continuousOn (fun k kc _ => o x k kc) (fun k kc _ => o y k kc) q (mem_univ q)

/-- **Near equal fields.** Let `Ψ` be continuous on the open set `O` and obey the two equations in the weak form there. Then it is zero near every point of `O` at which the two fields are equal and the two factors are not. `O` can be as small as one likes. -/
theorem no_joint_near [CompleteSpace W] {nb : X → Finset X} {U : X → ℝ → ℝ → ℝ} {w : ℝ → ℝ} {E : X → ℝ → ℝ → W →L[ℂ] W} {x y : X} (xy : x ≠ y) (hy : y ∈ nb x) (hx : x ∈ nb y) {O : Set (X × Fin 2 → ℝ)} (Oo : IsOpen O) {K : ℝ} (K0 : K ≠ 0)
    (cU : ∀ z, Continuous fun p : ℝ × ℝ => U z p.1 p.2) (cw : Continuous w) (cE : ∀ z, Continuous fun p : ℝ × ℝ => E z p.1 p.2) (comm : ∀ a f a' f' v, E x a f (E y a' f' v) = E y a' f' (E x a f v))
    {Ψ : (X × Fin 2 → ℝ) → W} (cΨ : ContinuousOn Ψ O) (o : ∀ k, IsCompact k → k ⊆ O → Obeys (law nb U w E x) K k Ψ) (o' : ∀ k, IsCompact k → k ⊆ O → Obeys (law nb U w E y) K k Ψ)
    {c : X × Fin 2 → ℝ} (hc : c ∈ O) (same : c (x, 1) = c (y, 1)) (differ : w (c (x, 0)) ≠ w (c (y, 0))) : ∀ᶠ q in 𝓝 c, Ψ q = 0 :=
  close_zero cw xy Oo cΨ (obeyed_reached xy hy hx Oo K0 cU cw cE comm cΨ o o') hc same differ
end

#print axioms slope_times
#print axioms times
#print axioms twice_times
#print axioms nice_of
#print axioms free_slope
#print axioms twice_free
#print axioms small
#print axioms twice_cont
#print axioms twice_zero
#print axioms pillar_smooth
#print axioms pillar_nonneg
#print axioms pillar_pos
#print axioms pillar_near
#print axioms pillar_free
#print axioms pieces
#print axioms carried
#print axioms half
#print axioms left_over
#print axioms Tame.next
#print axioms Tame.less
#print axioms step_tame
#print axioms step_comm
#print axioms mult_cont
#print axioms mult_slope
#print axioms mult_zero
#print axioms mult_test
#print axioms sum_test
#print axioms left_mult
#print axioms bell_tame
#print axioms room_compact
#print axioms bells_test
#print axioms bells_pos
#print axioms near_cont
#print axioms scaled
#print axioms zero_limit
#print axioms sum_cont
#print axioms small_tame
#print axioms small_at
#print axioms small_step
#print axioms plane
#print axioms near_shift
#print axioms bells_slant
#print axioms blurred
#print axioms slanted
#print axioms near_ball
#print axioms slanted_in
#print axioms dies
#print axioms line_zero
#print axioms pointed
#print axioms moved_over
#print axioms by_parts
#print axioms crossing
#print axioms crossing_zero
#print axioms square_nice
#print axioms signs_sum
#print axioms left_pair
#print axioms pot_split
#print axioms rest_free
#print axioms own_free
#print axioms metric_twice
#print axioms turn_law
#print axioms weakly
#print axioms meet_lead
#print axioms core
#print axioms factor_cont
#print axioms pot_cont
#print axioms solved_obeys
#print axioms path_zero
#print axioms soon
#print axioms wide_zero
#print axioms close_zero
#print axioms solved_reached
#print axioms obeyed_reached
#print axioms no_joint
#print axioms no_joint_weak
#print axioms factor_injective
#print axioms no_joint_gravity
#print axioms no_joint_gravity_weak
#print axioms no_joint_near
end Nojoint
