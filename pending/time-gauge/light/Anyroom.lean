import Anyclocks
import Travels
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/- **Light in a room of any shape.** `Travels` needs waves whose frequencies are whole multiples of one frequency. Here the frequencies can be anything. Every state of a field that never changes is a mixture of histories. In each of them the field has nearly a sharp value at every place and time, and these values follow the classical wave equation. No quanta are needed for this. What somebody finds who counts quanta is in `Counters`. How common the states with enough quanta are is in `Roomcount`. -/
namespace Anyroom
open scoped InnerProductSpace ComplexConjugate
open Overall Histories OneTime Accord Within Unfolds Matched Stored Waveclocks Allwaves Frequent Overtones Travels ContinuousLinearMap

section sums
variable {ι : Type*} {J : Type*} [Fintype J]

/-- Lengths of sums, for finitely many entries. -/
theorem mink {p q r : J → ℝ} {A B : ℝ} (A0 : 0 ≤ A) (B0 : 0 ≤ B) (r0 : ∀ j, 0 ≤ r j) (h : ∀ j, r j ≤ p j + q j) (hp : ∑ j, p j ^ 2 ≤ A ^ 2) (hq : ∑ j, q j ^ 2 ≤ B ^ 2) : ∑ j, r j ^ 2 ≤ (A + B) ^ 2 := by
  have c := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ p q
  have a := Real.sqrt_le_sqrt hp
  have b := Real.sqrt_le_sqrt hq
  rw [Real.sqrt_sq A0] at a
  rw [Real.sqrt_sq B0] at b
  have m := c.trans (mul_le_mul a b (Real.sqrt_nonneg _) A0)
  calc ∑ j, r j ^ 2 ≤ ∑ j, (p j + q j) ^ 2 := Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (r0 j) (h j) 2
    _ = ∑ j, p j ^ 2 + 2 * ∑ j, p j * q j + ∑ j, q j ^ 2 := by rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
    _ ≤ _ := by nlinarith

theorem minks {a : ι → J → ℝ} {g : ι → ℝ} {A : ℝ} (A0 : 0 ≤ A) (g0 : ∀ i, 0 ≤ g i) (a0 : ∀ i j, 0 ≤ a i j) (s : Finset ι) (h : ∀ i ∈ s, ∑ j, a i j ^ 2 ≤ A ^ 2) : ∑ j, (∑ i ∈ s, g i * a i j) ^ 2 ≤ ((∑ i ∈ s, g i) * A) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, add_mul]
    refine mink (p := fun j => g i * a i j) (q := fun j => ∑ i ∈ s, g i * a i j) (mul_nonneg (g0 i) A0) (mul_nonneg (Finset.sum_nonneg fun k _ => g0 k) A0) (fun j => Finset.sum_nonneg fun k _ => mul_nonneg (g0 k) (a0 k j)) (fun j => by rw [Finset.sum_insert hi]) ?_ (ih fun k hk => h k (Finset.mem_insert_of_mem hk))
    simp only [mul_pow]
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (h i (Finset.mem_insert_self i s)) (sq_nonneg _)

end sums

section wave
variable {κ : Type*} {E : Type*} [AddCommGroup E] [Module ℂ E]

/-- **A classical wave.** The room has the standing waves `u i` with the frequencies `ω i`. At the time `t` the wave `i` has the angle `w i`, moved on by its frequency. The space `E` contains the functions on the room. -/
noncomputable def picture (u : κ → E) (ω : κ → ℝ) (w : κ → ℂ) (s : Finset κ) (t : ℝ) : E := ∑ i ∈ s, (w i * turn (ω i * t)) • u i

theorem turn_moves (ω t : ℝ) : HasDerivAt (fun t : ℝ => turn (ω * t)) (Complex.I * ω * turn (ω * t)) t := by
  have a : HasDerivAt (fun t : ℝ => ((ω * t : ℝ) : ℂ) * Complex.I) ((ω : ℂ) * Complex.I) t := by
    have := ((hasDerivAt_id t).const_mul ω).ofReal_comp
    simp only [id, mul_one] at this
    exact this.mul_const _
  have b := a.cexp
  have e : (fun t : ℝ => turn (ω * t)) = fun t : ℝ => Complex.exp (((ω * t : ℝ) : ℂ) * Complex.I) := funext fun t => by simp [turn]
  rw [e]
  convert b using 1
  show Complex.I * ω * Complex.exp _ = Complex.exp _ * (ω * Complex.I)
  ring

/-- **It follows the wave equation.** Let `A` be the operator of the room, for instance the square of the speed of light times the second derivatives in space. Each standing wave obeys `A u = - ω ^ 2 u`. Then at every place, which is given here by a linear map `at_` from functions to numbers, the second derivative of the wave in time is `A` of the wave. -/
theorem follows {u : κ → E} {ω : κ → ℝ} (A : E →ₗ[ℂ] E) {s : Finset κ} (stands : ∀ i ∈ s, A (u i) = (-(ω i : ℂ) ^ 2) • u i) (w : κ → ℂ) (at_ : E →ₗ[ℂ] ℂ) (t : ℝ) :
    ∃ speed : ℝ → ℂ, (∀ t, HasDerivAt (fun t => at_ (picture u ω w s t)) (speed t) t) ∧ HasDerivAt speed (at_ (A (picture u ω w s t))) t := by
  have val : ∀ t, at_ (picture u ω w s t) = ∑ i ∈ s, w i * at_ (u i) * turn (ω i * t) := fun t => by
    rw [picture, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]; ring
  refine ⟨fun t => ∑ i ∈ s, w i * at_ (u i) * (Complex.I * ω i) * turn (ω i * t), fun t => ?_, ?_⟩
  · rw [funext val]
    refine (HasDerivAt.fun_sum fun i _ => (turn_moves (ω i) t).const_mul (w i * at_ (u i))).congr_deriv (Finset.sum_congr rfl fun i _ => by ring)
  · refine (HasDerivAt.fun_sum fun i _ => (turn_moves (ω i) t).const_mul (w i * at_ (u i) * (Complex.I * ω i))).congr_deriv ?_
    rw [picture, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [map_smul, stands i hi, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    linear_combination (w i * at_ (u i) * (ω i : ℂ) ^ 2 * turn (ω i * t)) * Complex.I_sq

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] {U : ℝ → V ≃ₗᵢ[ℂ] V} {S : Set ℝ} {b : κ → V →L[ℂ] V}

/-- **The field at a place.** Each wave has its strength `at_ (u i)` there, and the hand `b i` takes a quantum out of it. The reverse puts one in. -/
noncomputable def field (b : κ → V →L[ℂ] V) (u : κ → E) (s : Finset κ) (at_ : E →ₗ[ℂ] ℂ) : V →L[ℂ] V := ∑ i ∈ s, (at_ (u i) • b i + adjoint (at_ (u i) • b i))

theorem reverse (A B : V →L[ℂ] V) : adjoint (A * B) = adjoint B * adjoint A := star_mul A B

theorem turn_conj (a : ℝ) : conj (turn a) = turn (-a) := by
  have one : turn a * conj (turn a) = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, turn_norm]; simp
  have two : turn a * turn (-a) = 1 := by rw [← turn_add]; simp [turn]
  exact mul_left_cancel₀ (norm_ne_zero_iff.mp (by rw [turn_norm]; exact one_ne_zero)) (one.trans two.symm)

/-- If the reverse of a hand points nearly at `z`, then the hand points nearly at the mirror image of `z`. The hand takes a quantum out, and its reverse puts one in, so that `a a† = 1`. -/
theorem mirror {a : V →L[ℂ] V} (small : ‖a‖ ≤ 1) (full : a * adjoint a = 1) (v : V) {z : ℂ} (hz : ‖z‖ = 1) : ‖a v - conj z • v‖ ≤ ‖adjoint a v - z • v‖ := by
  have zz : conj z * z = 1 := by rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hz]; simp
  have e : a v - conj z • v = -(conj z • a (adjoint a v - z • v)) := by
    rw [map_sub, map_smul, ← ContinuousLinearMap.mul_apply a, full, ContinuousLinearMap.one_apply, smul_sub, smul_smul, zz, one_smul, neg_sub]
  rw [e, norm_neg, norm_smul, RCLike.norm_conj, hz, one_mul]
  exact Anyclocks.below small _

/-- **In each history the field has nearly a sharp value at every place and time, and this value is a classical wave.** The value is twice the real part of the wave. The error goes to zero with the error `y` of the positions. -/
theorem sharp (small : ∀ i, ‖b i‖ ≤ 1) (full : ∀ i, b i * adjoint (b i) = 1) {f : κ → ℝ} {s : Finset κ} {y : ℝ} {ψ : V} {w : κ → ℂ} (w1 : ∀ i, ‖w i‖ = 1) (goes : Anyclocks.Goes U S (fun i => adjoint (b i)) f s y ψ w) (u : κ → E) (at_ : E →ₗ[ℂ] ℂ) {t : ℝ} (ht : t ∈ S) :
    ‖field b u s at_ (U t ψ) - ((2 * (at_ (picture u (fun i => -f i) (fun i => conj (w i)) s t)).re : ℝ) : ℂ) • U t ψ‖ ≤ 2 * (∑ i ∈ s, ‖at_ (u i)‖) * y := by
  have e : ((2 * (at_ (picture u (fun i => -f i) (fun i => conj (w i)) s t)).re : ℝ) : ℂ) = ∑ i ∈ s, (at_ (u i) * conj (w i * turn (f i * t)) + conj (at_ (u i)) * (w i * turn (f i * t))) := by
    have : at_ (picture u (fun i => -f i) (fun i => conj (w i)) s t) = ∑ i ∈ s, at_ (u i) * conj (w i * turn (f i * t)) := by
      rw [picture, map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm, map_mul, turn_conj, neg_mul]
    have c : ∑ i ∈ s, conj (at_ (u i)) * (w i * turn (f i * t)) = conj (∑ i ∈ s, at_ (u i) * conj (w i * turn (f i * t))) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_mul, Complex.conj_conj]
    rw [Finset.sum_add_distrib, c, ← this, Complex.add_conj]
  rw [e, field, ContinuousLinearMap.sum_apply, Finset.sum_smul, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
  refine norm_sum_le_of_le _ fun i hi => ?_
  set z := w i * turn (f i * t)
  have z1 : ‖z‖ = 1 := by rw [norm_mul, w1, turn_norm, one_mul]
  have g : ‖adjoint (b i) (U t ψ) - z • U t ψ‖ ≤ y := goes i hi t ht
  have r := (mirror (small i) (full i) (U t ψ) z1).trans g
  have star : adjoint (at_ (u i) • b i) = conj (at_ (u i)) • adjoint (b i) := star_smul _ _
  have split : (at_ (u i) • b i + adjoint (at_ (u i) • b i)) (U t ψ) - (at_ (u i) * conj z + conj (at_ (u i)) * z) • U t ψ = at_ (u i) • (b i (U t ψ) - conj z • U t ψ) + conj (at_ (u i)) • (adjoint (b i) (U t ψ) - z • U t ψ) := by
    rw [star, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, smul_sub, smul_sub, smul_smul, smul_smul, add_smul]
    abel
  rw [split]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, RCLike.norm_conj, ← mul_add]
  exact (mul_le_mul_of_nonneg_left (add_le_add r g) (norm_nonneg _)).trans_eq (by ring)

end wave

section room
variable {κ : Type*} [Countable κ] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] {f : κ → ℝ}

/-- The waves of a field run by one law, each at its own rate, exactly and for ever. -/
theorem waves (f : κ → ℝ) (R : ℝ → W ≃ₗᵢ[ℂ] W) : Anyclocks.Runs (law (W := W) f R) Set.univ hand (fun k => -f k) 0 where
  small k := swap_small _ _
  others j k := by rw [hand_take, hand_take]; exact (take_com _ _).eq
  ticks k t _ v := by
    have := take_ticks (w := f) (W := W) R (Finsupp.single k 1) t v
    rw [energy_one, Nat.cast_one, one_mul] at this
    rw [hand_take, this, sub_self, norm_zero, zero_mul]

/-- `L` quanta in each wave of `s`. -/
noncomputable def all (s : Finset κ) (L : ℕ) : κ →₀ ℕ := ∑ k ∈ s, Finsupp.single k L

theorem steps [DecidableEq κ] {L : ℕ} {s : Finset κ} {Y : Field κ W →L[ℂ] Field κ W} (hY : Word hand L s Y) : ∃ q : κ →₀ ℕ, q ≤ all s L ∧ Y = take q := by
  induction hY with
  | none => exact ⟨0, zero_le _, (ContinuousLinearMap.ext fun f => same fun n => by rw [take_at, add_zero]; rfl)⟩
  | @more s k l Y hk hl _ ih =>
    obtain ⟨q, hq, rfl⟩ := ih
    refine ⟨Finsupp.single k l + q, ?_, by rw [hand_pow, take_add]⟩
    rw [all, Finset.sum_insert hk]
    exact add_le_add (Finsupp.single_le_single.mpr hl.le) hq

theorem hand_full (k : κ) : hand (W := W) k * adjoint (hand k) = 1 := by rw [hand_take]; exact lower_full _

theorem put_norm (q : κ →₀ ℕ) (v : Field κ W) : ‖adjoint (take (W := W) q) v‖ = ‖v‖ := raise_norm (σ := (· + q)) (hσ := add_left_injective q) v

/-- The reversed hands put quanta in. They run by the law as well, exactly and for ever. -/
theorem back_waves (f : κ → ℝ) (R : ℝ → W ≃ₗᵢ[ℂ] W) : Anyclocks.Runs (law (W := W) f R) Set.univ (fun k => adjoint (hand k)) f 0 where
  small k := by rw [LinearIsometryEquiv.norm_map]; exact swap_small _ _
  others j k := by rw [hand_take, hand_take]; exact (put_com _ _).eq
  ticks k t _ v := by
    have h := (waves f R).ticks k t (Set.mem_univ t)
    have e : adjoint (hand k) (law f R t v) = turn (f k * t) • law f R t (adjoint (hand k) v) := by
      refine ext_inner_left ℂ fun y => ?_
      obtain ⟨z, rfl⟩ := (law f R t).surjective y
      have a := h z
      rw [zero_mul] at a
      rw [adjoint_inner_right, sub_eq_zero.mp (norm_le_zero_iff.mp a), inner_smul_left, inner_smul_right, LinearIsometryEquiv.inner_map_map, LinearIsometryEquiv.inner_map_map, adjoint_inner_right, turn_conj, neg_mul, neg_neg]
    rw [e, sub_self, norm_zero, zero_mul]

/-- Steps of the reversed hands put a list of quanta in. -/
theorem steps_back [DecidableEq κ] {L : ℕ} {s : Finset κ} {Y : Field κ W →L[ℂ] Field κ W} (hY : Word (fun k => adjoint (hand k)) L s Y) : ∃ q : κ →₀ ℕ, Y = adjoint (take q) := by
  induction hY with
  | none =>
    refine ⟨0, ?_⟩
    have z : take (W := W) (0 : κ →₀ ℕ) = 1 := ContinuousLinearMap.ext fun f => same fun n => by rw [take_at, add_zero]; rfl
    rw [z]
    exact star_one _ |>.symm
  | @more s k l Y hk hl _ ih =>
    obtain ⟨q, rfl⟩ := ih
    refine ⟨q + Finsupp.single k l, ?_⟩
    have p : adjoint (hand (W := W) k) ^ l = adjoint (hand k ^ l) := (star_pow _ _).symm
    rw [p, hand_pow, ← take_add]
    exact (star_mul _ _).symm

/-- **Every state of a field that never changes is a mixture of histories in which every wave goes on.** The room can have any shape, and the frequencies can be anything. The rest of the universe can be anything with any law. Take any finite set `s` of `n` waves and any small number `x`. Then `Φ` is a mixture of histories that follow the law for ever. In each of them every wave of `s` has at all times the position where a wave of its frequency has to be, up to `x`. The mixture shows what `Φ` shows, up to `2 x`, for everything that leaves the reversed hands of these waves alone, for example for everything in the rest of the universe. No quanta are needed for this. They are needed as soon as somebody counts quanta, see `Counters.counters`. -/
theorem any_room [DecidableEq κ] (R : ℝ → W ≃ₗᵢ[ℂ] W) (s : Finset κ) {Φ : Field κ W} (one : ‖Φ‖ = 1) (rest : ∀ t, ∃ p : ℂ, law f R t Φ = p • Φ) {L : ℕ} (hL : L ≠ 0) {x : ℝ} (x0 : 0 < x) (x1 : x ≤ 1) (many : 4 * s.card / x ^ 3 ≤ L) :
    Anyclocks.Mixture (law f R) Set.univ (fun k => adjoint (hand k)) f s L Φ x (2 * x) := by
  have := (back_waves f R).histories le_rfl one le_rfl (fun t _ => by
    obtain ⟨p, hp⟩ := rest t
    have n := congrArg norm hp
    rw [LinearIsometryEquiv.norm_map, norm_smul, one, mul_one] at n
    exact ⟨p, n.symm, by rw [hp, sub_self, norm_zero]⟩) hL x0 x1 many fun Y hY => by
      obtain ⟨q, rfl⟩ := steps_back hY
      rw [put_norm, one]
      linarith [sq_nonneg x]
  simpa using this

omit [Countable κ] in
theorem all_energy (f : κ → ℝ) (s : Finset κ) (L : ℕ) : energy f (all s L) = L * ∑ k ∈ s, f k := by
  classical
  rw [all]
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, mul_zero]; exact Finsupp.sum_zero_index
  | insert k s hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, energy_add, ih, energy_one]; ring

end room

#print axioms mink
#print axioms minks
#print axioms turn_moves
#print axioms follows
#print axioms reverse
#print axioms turn_conj
#print axioms mirror
#print axioms sharp
#print axioms waves
#print axioms steps
#print axioms hand_full
#print axioms put_norm
#print axioms back_waves
#print axioms steps_back
#print axioms any_room
#print axioms all_energy
end Anyroom
