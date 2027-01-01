import Sizelife

/- **The size of a closed universe as the clock.** A size cannot be negative, so a state of the universe is fixed by its part with positive size. In the levels `n` of the size this is the condition `Turned`. It needs a mirror `S` of the matter that leaves the energy of the waves alone and turns the sign of the mass (`Mirror`). For a field with spin one half this is the well-known turn by which the sign of the mass has no meaning. Under this condition everything that the size can show is shown in one life of the universe, from the conformal time `- π / 2`, the big bang, to `π / 2`, the big crunch (`next_life`).

`every_life`: within one life the matter changes by a fixed amount. `there_are`: there are such states for every small enough mass, and the largest size, measured in the Compton wavelength of the field, can be chosen. `universe_clock`: with both, for every error `δ` there is a state of a closed universe that never changes, in which the size tells the time of the matter up to `δ`, and the matter changes. `pair_clock`: the matter is one wave of a field with spin one half, which is empty or filled with a particle and an antiparticle, or in a state between the two. -/
namespace Sizeclock
open ContinuousLinearMap Nearnumber Wavedial Sizedial Sizelife
open OneTime (turn turn_norm turn_add)
open Bodycourse Onedipole
open scoped ComplexConjugate InnerProductSpace

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- **The mirror of the matter.** `S` leaves the energy `h` alone and turns the sign of the mass. -/
structure Mirror (S h d : W →L[ℂ] W) : Prop where
  size : ∀ v, ‖S v‖ = ‖v‖
  twice : ∀ v, S (S v) = v
  keeps : ∀ v, S (h v) = h (S v)
  flips : ∀ v, S (d v) = -d (S v)

/-- **The part of the state with positive size fixes the state.** The level `n` of the size is even or odd in the size, as `n` is. So this condition says that the state at the size `- a` is the mirrored state at the size `a`, up to the sign `s`. -/
def Turned (S : W →L[ℂ] W) (s : ℂ) (φ : ℕ → W) : Prop := ∀ n, S (φ n) = (s * (-1) ^ n) • φ n

theorem turn_half (n : ℕ) : turn (n * Real.pi) = (-1) ^ n := by
  rw [← turn_pow, turn, Complex.exp_pi_mul_I]

/-- **The next life shows nothing new.** The mark that is half a round later leaves the mirrored matter. -/
theorem next_life {S : W →L[ℂ] W} {s : ℂ} {φ : ℕ → W} (turned : Turned S s φ) {J : ℕ} (J0 : J ≠ 0) (N : ℝ) (b : ℤ) : S (seen N J φ b) = s • seen N J φ (b + J) := by
  rw [seen, seen, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  have j : (J : ℝ) ≠ 0 := by exact_mod_cast J0
  have m : moment N J (b + J) n = moment N J b n * (-1) ^ n := by
    rw [moment, moment, if_pos hn, if_pos hn, mul_assoc, ← turn_half, ← turn_add]
    congr 2
    push_cast
    field_simp
    ring
  have c : conj ((-1 : ℂ) ^ n) = (-1) ^ n := by rw [map_pow, map_neg, map_one]
  rw [map_smul, turned, m, map_mul, c, smul_smul, smul_smul]
  congr 1
  ring

/-- The mark that is half a round later has the same chance. So the two marks with the sizes `a` and `- a` are one question to a universe that has only positive sizes. -/
theorem same_chance {S h d : W →L[ℂ] W} (mirror : Mirror S h d) {s : ℂ} (hs : s = 1 ∨ s = -1) {φ : ℕ → W} (turned : Turned S s φ) {J : ℕ} (J0 : J ≠ 0) (N : ℝ) (b : ℤ) : ‖seen N J φ (b + J)‖ = ‖seen N J φ b‖ := by
  have k := congrArg norm (next_life turned J0 N b)
  have one : ‖s‖ = 1 := by rcases hs with rfl | rfl <;> norm_num
  rw [mirror.size, norm_smul, one, one_mul] at k
  exact k.symm

/-- **The mark also says whether the universe grows or shrinks.** In the mark `b` the momentum of the size is nearly `√(2 N) sin (b π / (2 K))`. It is negative before the largest size, when the universe grows, and positive after it, because the energy of the size is negative. A quarter of a round turns the size into the momentum, so this follows from `shows_size`. -/
theorem shows_push {N : ℝ} {K : ℕ} (K0 : 0 < K) (le : ((2 * K : ℕ) : ℝ) ≤ N) (b : ℤ) (T : Finset ℕ) :
    ∑ n ∈ T, ‖push (moment N (2 * K) b) n - ((√(2 * N) * Real.sin (b * (Real.pi / (2 * K : ℕ))) : ℝ) : ℂ) • moment N (2 * K) b n‖ ^ 2 ≤ 2 * N * (2 * ((2 * K : ℕ) + 1) ^ 2 / N ^ 2 + 4 / (2 * K : ℕ)) := by
  have k : (K : ℝ) ≠ 0 := by exact_mod_cast K0.ne'
  have quarter : ((b + K : ℤ) : ℝ) * (Real.pi / (2 * K : ℕ)) = b * (Real.pi / (2 * K : ℕ)) + Real.pi / 2 := by
    push_cast
    field_simp
  have root : turn (Real.pi / 2) = Complex.I := by
    rw [turn]
    push_cast
    exact Complex.exp_pi_div_two_mul_I
  have m : ∀ n, moment N (2 * K) (b + K) n = Complex.I ^ n * moment N (2 * K) b n := fun n => by
    rw [moment, moment]
    split_ifs
    · rw [quarter, mul_add, turn_add, ← turn_pow, root]
      ring
    · rw [mul_zero]
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun n _ => ?_)) (shows_size (by omega) le (b + K) T)
  have e : size (moment N (2 * K) (b + K)) n - ((√(2 * N) * Real.cos (((b + K : ℤ) : ℝ) * (Real.pi / (2 * K : ℕ))) : ℝ) : ℂ) • moment N (2 * K) (b + K) n = (-Complex.I ^ n) * (push (moment N (2 * K) b) n - ((√(2 * N) * Real.sin (b * (Real.pi / (2 * K : ℕ))) : ℝ) : ℂ) • moment N (2 * K) b n) := by
    rw [quarter, Real.cos_add_pi_div_two, size, push]
    simp only [smul_eq_mul, m]
    rcases n with _ | n
    · simp
      ring
    · simp only [Nat.add_sub_cancel, pow_succ]
      push_cast
      linear_combination (((√2 : ℝ) : ℂ)⁻¹ * (√((n : ℝ) + 1) : ℂ) * Complex.I ^ n * moment N (2 * K) b n) * Complex.I_sq
  rw [e, norm_mul, norm_neg, norm_pow, Complex.norm_I, one_pow, one_mul]

section matter
variable [CompleteSpace W]

theorem own_mirror (S : W →L[ℂ] W) (v : W) : own (S v) = S * own v * adjoint S := ContinuousLinearMap.ext fun w => by
  change own (S v) w = S (own v (adjoint S w))
  rw [own, own, Friedmann.step_at, Friedmann.step_at, map_smul, adjoint_inner_right]

theorem mirror_near {S : W →L[ℂ] W} (same : ∀ v, ‖S v‖ = ‖v‖) (a b : W) : ‖own (S a) - own (S b)‖ ≤ ‖own a - own b‖ := by
  have s1 : ‖S‖ ≤ 1 := opNorm_le_bound _ zero_le_one fun v => by rw [same, one_mul]
  have s2 : ‖adjoint S‖ ≤ 1 := by rwa [LinearIsometryEquiv.norm_map]
  rw [own_mirror, own_mirror, ← sub_mul, ← mul_sub]
  calc ‖S * (own a - own b) * adjoint S‖ ≤ ‖S‖ * ‖own a - own b‖ * ‖adjoint S‖ := (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ 1 * ‖own a - own b‖ * 1 := by gcongr
    _ = ‖own a - own b‖ := by ring

theorem sign_one {s : ℂ} (hs : s = 1 ∨ s = -1) : ‖s‖ = 1 ∧ s * s = 1 := by
  rcases hs with rfl | rfl <;> norm_num

/-- **The matter changes within one life.** At some conformal time between the big bang and the big crunch the state of the matter, times `√(4 K)` and without its phase, differs by more than `y` from its state at the largest size. The marks `-K` to `K` stand for the times from `- π / 2` to `π / 2`. -/
def Alters (N : ℝ) (K : ℕ) (φ : ℕ → W) (y : ℝ) : Prop := ∃ b : ℤ, |b| ≤ K ∧ y < 4 * K * ‖own (seen N (2 * K) φ b) - own (seen N (2 * K) φ 0)‖

/-- If the matter stays nearly the same in one life, it stays nearly the same in a whole round. -/
theorem one_life {S : W →L[ℂ] W} (same : ∀ v, ‖S v‖ = ‖v‖) {s : ℂ} (hs : s = 1 ∨ s = -1) {φ : ℕ → W} (turned : Turned S s φ) {N z : ℝ} {K : ℕ} (still : ∀ b : ℤ, |b| ≤ K → ‖own (seen N (2 * K) φ b) - own (seen N (2 * K) φ 0)‖ ≤ z) {k : ℕ} (hk : k < 2 * (2 * K)) : ‖own (left N (2 * K) φ k) - own (left N (2 * K) φ 0)‖ ≤ 3 * z := by
  obtain ⟨s1, ss⟩ := sign_one hs
  have J0 : 2 * K ≠ 0 := by omega
  have z0 : 0 ≤ z := (norm_nonneg _).trans (still 0 (by simp))
  have start : left N (2 * K) φ 0 = seen N (2 * K) φ 0 := by
    rw [← left_round J0]
    exact (seen_left J0 N φ (by push_cast; omega)).symm
  have at_k : left N (2 * K) φ k = seen N (2 * K) φ (-k) := by
    rw [← left_round J0]
    exact (seen_left J0 N φ (by push_cast; omega)).symm
  have over : ∀ b : ℤ, own (S (seen N (2 * K) φ b)) = own (seen N (2 * K) φ (b + (2 * K : ℕ))) := fun b => by
    rw [next_life turned J0, own_turn s1]
  rw [start]
  by_cases low : k ≤ K
  · rw [at_k]
    exact (still (-k) (by rw [abs_le]; omega)).trans (by linarith)
  by_cases high : 3 * K ≤ k
  · rw [← seen_left J0 N φ (b := 2 * (2 * K : ℕ) - k) (by ring)]
    exact (still _ (by rw [abs_le]; push_cast; omega)).trans (by linarith)
  · have mid : |(-(k : ℤ) + (2 * K : ℕ))| ≤ K := by rw [abs_le]; push_cast; omega
    have a : own (left N (2 * K) φ k) = own (S (seen N (2 * K) φ (-k + (2 * K : ℕ)))) := by
      rw [over]
      have e : seen N (2 * K) φ (-k + (2 * K : ℕ) + (2 * K : ℕ)) = seen N (2 * K) φ (-k) := by
        rw [seen_left J0 N φ (k := k) (by push_cast; ring), at_k]
      rw [e, at_k]
    have b : own (S (seen N (2 * K) φ (-K))) = own (seen N (2 * K) φ K) := by
      rw [over]
      congr 2
      push_cast
      ring
    have c1 := (mirror_near same _ _).trans (still _ mid)
    have c2 := (mirror_near same _ _).trans (still (-K) (by simp))
    have c3 := still K (by simp)
    rw [b, norm_sub_rev] at c2
    rw [a]
    have e : own (S (seen N (2 * K) φ (-k + (2 * K : ℕ)))) - own (seen N (2 * K) φ 0) = (own (S (seen N (2 * K) φ (-k + (2 * K : ℕ)))) - own (S (seen N (2 * K) φ 0))) + (own (S (seen N (2 * K) φ 0)) - own (seen N (2 * K) φ K)) + (own (seen N (2 * K) φ K) - own (seen N (2 * K) φ 0)) := by abel
    rw [e]
    refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
    linarith

/-- **In every such universe the matter changes within its one life.** The matter has finitely many levels, and no state is left alone both by `h` and by `d`. The mass times the largest size lies between two fixed bounds. Then the change `y` and the needed number of marks do not depend on the state. -/
theorem every_life [FiniteDimensional ℂ W] {G m₀ : ℝ} (G0 : 0 ≤ G) (m0 : 0 < m₀) {S h d : W →L[ℂ] W} (self : adjoint h = h) (sym : adjoint d = d) (apart : Apart h d) (mirror : Mirror S h d) :
    ∃ (y : ℝ) (K₀ : ℕ), 0 < y ∧ 1 ≤ K₀ ∧ ∀ (R μ : ℝ) (s : ℂ) (φ : ℕ → W) (K : ℕ), s = 1 ∨ s = -1 → |μ| * ‖d‖ * √(R + 1 / 2) ≤ G → m₀ ≤ μ * largest R → Closed R μ h d φ → Turned S s φ → K₀ ≤ K → ((2 * K : ℕ) : ℝ) ≤ R - 1 / 2 → Alters (R - 1 / 2) K φ y := by
  have apart' : Apart (-h) (-d) := fun q one ⟨a, ha⟩ ⟨b, hb⟩ => apart q one ⟨-a, by rw [neg_smul, ← ha, ContinuousLinearMap.neg_apply, neg_neg]⟩ ⟨-b, by rw [neg_smul, ← hb, ContinuousLinearMap.neg_apply, neg_neg]⟩
  obtain ⟨y, J₀, y0, J2, change⟩ := Exactmarks.every_change (W := W) one_pos G0 (by positivity : 0 < m₀ / 2) (by rw [map_neg, self]) (by rw [map_neg, sym]) apart'
  refine ⟨y / 3, J₀, by positivity, by omega, fun R μ s φ K hs hG hm c turned hK le => ?_⟩
  have K0 : K ≠ 0 := by omega
  have k0 : (0 : ℝ) < K := by positivity
  have strong : m₀ / 2 ≤ μ * (√2)⁻¹ * √((R - 1 / 2) / 1) := by
    have e : μ * (√2)⁻¹ * √((R - 1 / 2) / 1) = μ * largest R / 2 := by
      have two : (√2)⁻¹ = √2 / 2 := by
        rw [inv_eq_iff_eq_inv, inv_div, eq_div_iff (by positivity), Real.mul_self_sqrt zero_le_two]
      rw [div_one, largest, Real.sqrt_mul zero_le_two, two]
      ring
    rw [e]
    linarith
  obtain ⟨b, hb, lt⟩ := change (μ * (√2)⁻¹) (R - 1 / 2) φ (2 * K) (tied hG) strong ((closed_still sym).mp c) (by omega) (by rwa [div_one])
  rw [div_one] at lt
  by_contra no
  have still : ∀ b : ℤ, |b| ≤ K → ‖own (seen (R - 1 / 2) (2 * K) φ b) - own (seen (R - 1 / 2) (2 * K) φ 0)‖ ≤ y / 3 / (4 * K) := fun b hb => by
    rw [le_div_iff₀' (by positivity)]
    exact not_lt.mp fun lt => no ⟨b, hb, lt⟩
  have k := mul_le_mul_of_nonneg_left (one_life mirror.size hs turned still hb) (by positivity : (0 : ℝ) ≤ 2 * (2 * K : ℕ))
  have e : (2 * (2 * K : ℕ) : ℝ) * (3 * (y / 3 / (4 * K))) = y := by
    push_cast
    field_simp
    ring
  rw [e] at k
  exact absurd lt (not_lt.mpr k)

/-- What is left of the equation without time at the level `n`. -/
noncomputable def rest (R μ : ℝ) (h d : W →L[ℂ] W) (φ : ℕ → W) (n : ℕ) : W := (R - 1 / 2 - n : ℂ) • φ n + h (φ n) + (μ : ℂ) • d (size φ n)

omit [CompleteSpace W] in
theorem closed_rest {R μ : ℝ} {h d : W →L[ℂ] W} {φ : ℕ → W} : (∀ n, -((1 / 2 : ℂ) • (push (push φ) n + size (size φ) n)) + (R : ℂ) • φ n + h (φ n) + (μ : ℂ) • d (size φ n) = 0) ↔ ∀ n, rest R μ h d φ n = 0 := by
  refine forall_congr' fun n => iff_of_eq (congrArg (· = 0) ?_)
  rw [levels, rest]
  module

/-- The state together with its mirrored state, with the sign `s`. -/
noncomputable def both (S : W →L[ℂ] W) (s : ℂ) (φ : ℕ → W) (n : ℕ) : W := φ n + (s * (-1) ^ n) • S (φ n)

omit [CompleteSpace W] in
theorem both_size (S : W →L[ℂ] W) (s : ℂ) (φ : ℕ → W) (n : ℕ) : size (both S s φ) n = size φ n - (s * (-1) ^ n) • S (size φ n) := by
  rcases n with _ | n
  · simp only [size, both, Nat.cast_zero, Real.sqrt_zero, Complex.ofReal_zero, zero_smul, zero_add, map_smul, pow_zero, pow_one]
    module
  · simp only [size, both, map_smul, map_add, add_tsub_cancel_right, pow_succ]
    module

omit [CompleteSpace W] in
theorem both_rest {S h d : W →L[ℂ] W} (mirror : Mirror S h d) (R μ : ℝ) (s : ℂ) {φ : ℕ → W} {n : ℕ} (zero : rest R μ h d φ n = 0) : rest R μ h d (both S s φ) n = 0 := by
  have e : rest R μ h d (both S s φ) n = rest R μ h d φ n + (s * (-1) ^ n) • S (rest R μ h d φ n) := by
    rw [rest, both_size, both, rest]
    simp only [map_add, map_sub, map_smul, mirror.keeps, mirror.flips]
    module
  rw [e, zero, map_zero, smul_zero, add_zero]

omit [CompleteSpace W] in
theorem both_turned {S h d : W →L[ℂ] W} (mirror : Mirror S h d) {s : ℂ} (hs : s = 1 ∨ s = -1) (φ : ℕ → W) : Turned S s (both S s φ) := fun n => by
  have u : (s * (-1) ^ n) * (s * (-1) ^ n) = 1 := by
    have : ((-1 : ℂ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; norm_num
    linear_combination (sign_one hs).2 * ((-1 : ℂ) ^ n * (-1) ^ n) + this
  rw [both, map_add, map_smul, mirror.twice, smul_add, smul_smul, u, one_smul, add_comm]

omit [CompleteSpace W] in
/-- **Every universe has a part that is fixed by positive sizes.** Out of every solution one gets a solution with the condition `Turned`, with the same constant `R`. -/
theorem chosen {S h d : W →L[ℂ] W} (mirror : Mirror S h d) {R μ : ℝ} {φ : ℕ → W} (c : Closed R μ h d φ) : ∃ (s : ℂ) (χ : ℕ → W), (s = 1 ∨ s = -1) ∧ Closed R μ h d χ ∧ Turned S s χ := by
  have add : ∀ n, ‖both S 1 φ n‖ ^ 2 + ‖both S (-1) φ n‖ ^ 2 = 4 * ‖φ n‖ ^ 2 := fun n => by
    have k := parallelogram_law_with_norm ℂ (φ n) ((-1 : ℂ) ^ n • S (φ n))
    rw [norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul, mirror.size] at k
    rw [both, both, one_mul, neg_one_mul, neg_smul, ← sub_eq_add_neg]
    linarith
  have total : HasSum (fun n => ‖both S 1 φ n‖ ^ 2 + ‖both S (-1) φ n‖ ^ 2) 4 := by
    simp only [add]
    simpa using c.one.mul_left 4
  have s1 : Summable fun n => ‖both S 1 φ n‖ ^ 2 := Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => le_add_of_nonneg_right (sq_nonneg _)) total.summable
  have s2 : Summable fun n => ‖both S (-1) φ n‖ ^ 2 := Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => le_add_of_nonneg_left (sq_nonneg _)) total.summable
  have four := (s1.hasSum.add s2.hasSum).unique total
  have some : ∃ s : ℂ, (s = 1 ∨ s = -1) ∧ Summable (fun n => ‖both S s φ n‖ ^ 2) ∧ 0 < ∑' n, ‖both S s φ n‖ ^ 2 := by
    by_cases pos : 0 < ∑' n, ‖both S 1 φ n‖ ^ 2
    · exact ⟨1, Or.inl rfl, s1, pos⟩
    · exact ⟨-1, Or.inr rfl, s2, by linarith⟩
  obtain ⟨s, hs, sum, pos⟩ := some
  set r := ∑' n, ‖both S s φ n‖ ^ 2 with hr
  refine ⟨s, fun n => (((√r)⁻¹ : ℝ) : ℂ) • both S s φ n, hs, ⟨?_, closed_rest.mpr fun n => ?_⟩, fun n => ?_⟩
  · have k := sum.hasSum.mul_left r⁻¹
    rw [← hr, inv_mul_cancel₀ pos.ne'] at k
    refine k.congr_fun fun n => ?_
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow, inv_pow, Real.sq_sqrt pos.le]
  · have k := both_rest mirror R μ s (closed_rest.mp c.zero n)
    have e : rest R μ h d (fun n => (((√r)⁻¹ : ℝ) : ℂ) • both S s φ n) n = (((√r)⁻¹ : ℝ) : ℂ) • rest R μ h d (both S s φ) n := by
      simp only [rest, size, map_smul, map_add]
      module
    rw [e, k, smul_zero]
  · rw [map_smul, both_turned mirror hs φ n, smul_comm]

/-- **There are such universes of every size.** `M` is the largest size times the mass, which is the largest size measured in the Compton wavelength of the field. It can be chosen. For every small enough mass `μ` there is a state with total energy zero, in which the largest size times the mass is as near to `M` as one likes. -/
theorem there_are [FiniteDimensional ℂ W] [Nontrivial W] {S h d : W →L[ℂ] W} (self : adjoint h = h) (sym : adjoint d = d) (mirror : Mirror S h d) {M δ : ℝ} (M0 : 0 < M) (δ0 : 0 < δ) :
    ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ μ, 0 < μ → μ ≤ μ₀ → ∃ (R : ℝ) (s : ℂ) (φ : ℕ → W), (s = 1 ∨ s = -1) ∧ Closed R μ h d φ ∧ Turned S s φ ∧ |μ * largest R - M| ≤ δ := by
  obtain ⟨l₀, l00, all⟩ := Anystrength.any_strength (W := W) one_pos (h := -h) (d := -d) (by rw [map_neg, self]) (by rw [map_neg, sym]) (half_pos M0) (half_pos δ0)
  have two : (√2)⁻¹ * 2 = √2 := by
    rw [inv_mul_eq_iff_eq_mul₀ (by positivity), Real.mul_self_sqrt zero_le_two]
  refine ⟨l₀ * √2, by positivity, fun μ μ0 le => ?_⟩
  obtain ⟨E, φ, st, near⟩ := all (μ * (√2)⁻¹) (by positivity) (by rwa [← div_eq_mul_inv, div_le_iff₀ (by positivity)])
  have c : Closed (E + 1 / 2) μ h d φ := (closed_still sym).mpr (by rwa [add_sub_cancel_right])
  obtain ⟨s, χ, hs, cχ, turned⟩ := chosen mirror c
  refine ⟨E + 1 / 2, s, χ, hs, cχ, turned, ?_⟩
  have e : μ * largest (E + 1 / 2) - M = 2 * (μ * (√2)⁻¹ * √(E / 1) - M / 2) := by
    rw [largest, add_sub_cancel_right, div_one, Real.sqrt_mul zero_le_two]
    linear_combination -(μ * √E) * two
  rw [e, abs_mul, abs_two]
  linarith

theorem enough {Q δ J N : ℝ} (Q0 : 0 ≤ Q) (j1 : 1 ≤ J) (big : J ^ 2 ≤ N) (mJ : 2 * Q + 12 < J * δ) : Q * (1 / N + 1 / J ^ 2) ≤ δ ∧ 2 * (J + 1) ^ 2 / N ^ 2 + 4 / J ≤ δ ∧ 1 / (2 * J) ≤ δ := by
  have j : 0 < J := by linarith
  have N0 : 0 < N := (by positivity : 0 < J ^ 2).trans_le big
  have a1 : 1 / J ^ 2 ≤ 1 / J := one_div_le_one_div_of_le j (by nlinarith)
  have a2 : 1 / N ≤ 1 / J ^ 2 := one_div_le_one_div_of_le (by positivity) big
  refine ⟨?_, ?_, ?_⟩
  · refine (mul_le_mul_of_nonneg_left (by linarith : 1 / N + 1 / J ^ 2 ≤ 2 * (1 / J)) Q0).trans ?_
    rw [← mul_assoc, mul_one_div, div_le_iff₀ j]
    linarith
  · have b : 2 * (J + 1) ^ 2 / N ^ 2 ≤ 8 * (1 / J) := by
      have c : 2 * (J + 1) ^ 2 ≤ 8 * J ^ 2 := by nlinarith
      have d : (J ^ 2) ^ 2 ≤ N ^ 2 := pow_le_pow_left₀ (by positivity) big 2
      refine (div_le_div₀ (by positivity) c (by positivity) d).trans ?_
      have e : 8 * J ^ 2 / (J ^ 2) ^ 2 = 8 * (1 / J ^ 2) := by field_simp
      rw [e]
      linarith
    have c : 4 / J = 4 * (1 / J) := by ring
    have d : 12 * (1 / J) ≤ δ := by
      rw [mul_one_div, div_le_iff₀ j]
      linarith
    linarith
  · rw [div_le_iff₀ (by positivity)]
    linarith

/-- **Time out of a closed universe that never changes, with its size as the clock.** The matter has any energy `h` and a mass that acts by any quantity `d`, on finitely many levels. No state of the matter is left alone by both, and there is a mirror `S`. The largest size `M`, measured in the Compton wavelength of the field, can be chosen. Then there is a fixed `y`, and for every error `δ` and every small enough mass `μ` there is a state `φ` of size and matter, with radiation of the constant `R`, for which:
* the total energy is zero, in the equation that general relativity gives (`Closed`), so nothing depends on time;
* the state is fixed by positive sizes (`Turned`);
* the largest size times the mass is `M`, up to `δ`;
* `4 K` marks of the size exclude each other, and in the mark `b` the universe has the size `largest R * cos (b π / (2 K))`, up to the share `δ` of the squared largest size;
* the marks tell one solution of Schrödinger's equation in a universe of this size, up to the error `δ` (`Story`);
* the matter changes by more than `y` within one life of the universe, between the big bang at the mark `-K` and the big crunch at the mark `K` (`Alters`). -/
theorem universe_clock [FiniteDimensional ℂ W] [Nontrivial W] {S h d : W →L[ℂ] W} (self : adjoint h = h) (sym : adjoint d = d) (apart : Apart h d) (mirror : Mirror S h d) {M : ℝ} (M0 : 0 < M) :
    ∃ y : ℝ, 0 < y ∧ ∀ δ : ℝ, 0 < δ → ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ μ, 0 < μ → μ ≤ μ₀ → ∃ (R : ℝ) (s : ℂ) (φ : ℕ → W) (K : ℕ), 0 < K ∧ 1 / (4 * K : ℝ) ≤ δ ∧ (s = 1 ∨ s = -1) ∧ |μ * largest R - M| ≤ δ ∧
      Closed R μ h d φ ∧ Turned S s φ ∧
      (∀ (b : ℤ) (T : Finset ℕ), ∑ n ∈ T, ‖size (moment (R - 1 / 2) (2 * K) b) n - ((largest R * Real.cos (b * (Real.pi / (2 * K : ℕ))) : ℝ) : ℂ) • moment (R - 1 / 2) (2 * K) b n‖ ^ 2 ≤ δ * largest R ^ 2) ∧
      Story h d R μ φ (2 * K) δ ∧ Alters (R - 1 / 2) K φ y := by
  set m₁ := M / 2 with hm₁
  set m₂ := 2 * M with hm₂
  have m1 : 0 < m₁ := by positivity
  have m2 : 0 < m₂ := by positivity
  set G := ‖d‖ * √(m₂ ^ 2 / 2 + 1) with hG
  have G0 : 0 ≤ G := by positivity
  obtain ⟨Q, Q0, tell⟩ := every_story (W := W) (norm_nonneg h) G0
  obtain ⟨y, K₀, y0, K1, change⟩ := every_life G0 m1 self sym apart mirror
  refine ⟨y, y0, fun δ δ0 => ?_⟩
  obtain ⟨μ₁, μ10, states⟩ := there_are self sym mirror M0 (lt_min δ0 (half_pos M0))
  obtain ⟨k, hk⟩ := exists_nat_gt ((2 * Q + 12) / δ)
  rw [div_lt_iff₀ δ0] at hk
  set K := K₀ + k with hK
  have kK : (k : ℝ) ≤ (2 * K : ℕ) := by exact_mod_cast (by omega : k ≤ 2 * K)
  have j1 : (1 : ℝ) ≤ (2 * K : ℕ) := by exact_mod_cast (by omega : 1 ≤ 2 * K)
  have j : (0 : ℝ) < (2 * K : ℕ) := by linarith
  refine ⟨min μ₁ (min 1 (m₁ / (2 * (2 * K : ℕ)))), lt_min μ10 (lt_min one_pos (by positivity)), fun μ μ0 le => ?_⟩
  obtain ⟨R, s, φ, hs, c, turned, both⟩ := states μ μ0 (le.trans (min_le_left _ _))
  have hM := abs_le.mp (both.trans (min_le_right _ _))
  have low : m₁ ≤ μ * largest R := by linarith
  have high : μ * largest R ≤ m₂ := by linarith
  have le1 : μ ≤ 1 := le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have le2 : μ * (2 * (2 * K : ℕ)) ≤ m₁ := (le_div_iff₀ (by positivity)).mp (le.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have L0 : 0 < largest R := pos_of_mul_pos_right (m1.trans_le low) μ0.le
  have N0 : 0 < 2 * (R - 1 / 2) := Real.sqrt_pos.mp L0
  have LL : largest R ^ 2 = 2 * (R - 1 / 2) := Real.sq_sqrt N0.le
  have long : 2 * ((2 * K : ℕ) : ℝ) ≤ largest R := le_of_mul_le_mul_left (le2.trans low) μ0
  have big : ((2 * K : ℕ) : ℝ) ^ 2 ≤ R - 1 / 2 := by
    have := pow_le_pow_left₀ (by positivity) long 2
    rw [LL] at this
    nlinarith
  have fits : ((2 * K : ℕ) : ℝ) ≤ R - 1 / 2 := le_trans (by nlinarith) big
  have tie : |μ| * ‖d‖ * √(R + 1 / 2) ≤ G := by
    rw [abs_of_pos μ0, hG, mul_comm μ, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg d)
    nth_rw 1 [← Real.sqrt_sq μ0.le]
    rw [← Real.sqrt_mul (sq_nonneg μ)]
    refine Real.sqrt_le_sqrt ?_
    have a := pow_le_pow_left₀ (by positivity) high 2
    rw [mul_pow, LL] at a
    have b : μ ^ 2 ≤ 1 := pow_le_one₀ μ0.le le1
    nlinarith
  obtain ⟨e1, e2, e3⟩ := enough Q0 j1 big (hk.trans_le (mul_le_mul_of_nonneg_right kK δ0.le))
  obtain ⟨f1, f2, f3, ψ, f4, f5⟩ := tell h d R μ φ (2 * K) self sym le_rfl tie c (by omega) fits
  refine ⟨R, s, φ, K, by omega, ?_, hs, both.trans (min_le_left _ _), c, turned, fun b T => ?_, ⟨f1, by linarith, fun b hb => (f3 b hb).trans e1, ψ, f4, fun b hb => (f5 b hb).trans e1⟩, change R μ s φ K hs tie low c turned (by omega) fits⟩
  · refine le_trans (le_of_eq ?_) e3
    push_cast
    ring
  · refine (shows_size (by omega) fits b T).trans ?_
    rw [LL, mul_comm δ]
    exact mul_le_mul_of_nonneg_left e2 N0.le
end matter

section pair
open Lawstands (Two)
open Stored (at_add at_smul same)
open Movedatom (upper)
open Inquanta (flip flip_at flip_sym upper_at upper_sym two_norm)

/-- The mirror of one wave with spin one half: the filled wave changes its sign. -/
noncomputable def turner : Two →L[ℂ] Two := 1 - (2 : ℂ) • upper

theorem turner_at (v : Two) (b : Bool) : turner v b = if b then -v true else v false := by
  rw [turner, ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, ContinuousLinearMap.smul_apply, sub_eq_add_neg, ← neg_smul, at_add, at_smul, upper_at]
  cases b <;> simp
  ring

/-- **A massive field with spin one half in a closed universe.** One of its waves is empty or filled with a particle and an antiparticle. The pair has the energy `2 ν` in conformal time. The mass takes the empty wave to the filled one and back. -/
theorem pair_mirror (ν : ℝ) : Mirror turner (((2 * ν : ℝ) : ℂ) • upper) (flip 1) where
  size v := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), two_norm, two_norm v, turner_at, turner_at]
    simp
  twice v := same fun b => by
    rw [turner_at, turner_at, turner_at]
    cases b <;> simp
  keeps v := same fun b => by
    rw [turner_at]
    simp only [ContinuousLinearMap.smul_apply, at_smul, upper_at, turner_at]
    cases b <;> simp
  flips v := same fun b => by
    rw [← neg_one_smul ℂ (flip 1 (turner v)), at_smul, turner_at, flip_at, flip_at, flip_at, turner_at]
    cases b <;> simp

/-- **Matter and antimatter come and go in a universe that never changes, and its size tells when.** This is `universe_clock` for one wave of a massive field with spin one half. -/
theorem pair_clock {ν M : ℝ} (ν0 : ν ≠ 0) (M0 : 0 < M) :
    ∃ y : ℝ, 0 < y ∧ ∀ δ : ℝ, 0 < δ → ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ μ, 0 < μ → μ ≤ μ₀ → ∃ (R : ℝ) (s : ℂ) (φ : ℕ → Two) (K : ℕ), 0 < K ∧ 1 / (4 * K : ℝ) ≤ δ ∧ (s = 1 ∨ s = -1) ∧ |μ * largest R - M| ≤ δ ∧
      Closed R μ (((2 * ν : ℝ) : ℂ) • upper) (flip 1) φ ∧ Turned turner s φ ∧
      (∀ (b : ℤ) (T : Finset ℕ), ∑ n ∈ T, ‖size (moment (R - 1 / 2) (2 * K) b) n - ((largest R * Real.cos (b * (Real.pi / (2 * K : ℕ))) : ℝ) : ℂ) • moment (R - 1 / 2) (2 * K) b n‖ ^ 2 ≤ δ * largest R ^ 2) ∧
      Story (((2 * ν : ℝ) : ℂ) • upper) (flip 1) R μ φ (2 * K) δ ∧ Alters (R - 1 / 2) K φ y := by
  haveI : FiniteDimensional ℂ Two := Evenatom.two_fin
  haveI : Nontrivial Two := Evenchance.two_more
  exact universe_clock (by rw [LinearIsometryEquiv.map_smulₛₗ, upper_sym, Complex.conj_ofReal]) (flip_sym 1) (Atomintime.atom_apart (by positivity)) (pair_mirror ν) M0
end pair

#print axioms turn_half
#print axioms next_life
#print axioms same_chance
#print axioms shows_push
#print axioms own_mirror
#print axioms mirror_near
#print axioms sign_one
#print axioms one_life
#print axioms every_life
#print axioms closed_rest
#print axioms both_size
#print axioms both_rest
#print axioms both_turned
#print axioms chosen
#print axioms there_are
#print axioms enough
#print axioms universe_clock
#print axioms turner_at
#print axioms pair_mirror
#print axioms pair_clock
end Sizeclock
