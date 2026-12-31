import Anyclocks
import Travels
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/- **Light in a room of any shape.** `Travels` needs waves whose frequencies are whole multiples of one frequency. Here the frequencies can be anything. Every state of a field that never changes and has enough quanta is a mixture of histories. In each of them the field has nearly a sharp value at every place and time, and these values follow the classical wave equation. In a room with finitely many waves this holds for nearly all states that never change, up to a high energy. -/
namespace Anyroom
open scoped InnerProductSpace ComplexConjugate
open Overall Histories OneTime Accord Within Unfolds Matched Stored Waveclocks Allwaves Frequent Overtones Travels ContinuousLinearMap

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

/-- **In each history the field has nearly a sharp value at every place and time, and this value is a classical wave.** The value is twice the real part of the wave. The error goes to zero with the error `y` of the positions. -/
theorem sharp (small : ∀ i, ‖b i‖ ≤ 1) {ω : κ → ℝ} {s : Finset κ} {y : ℝ} {ψ : V} {w : κ → ℂ} (one : ‖ψ‖ = 1) (w1 : ∀ i, ‖w i‖ = 1) (goes : Anyclocks.Goes U S b ω s y ψ w) (u : κ → E) (at_ : E →ₗ[ℂ] ℂ) {t : ℝ} (ht : t ∈ S) :
    ‖field b u s at_ (U t ψ) - ((2 * (at_ (picture u ω w s t)).re : ℝ) : ℂ) • U t ψ‖ ≤ (∑ i ∈ s, ‖at_ (u i)‖) * (y + √(2 * y)) := by
  have n : ‖U t ψ‖ = 1 := by rw [LinearIsometryEquiv.norm_map, one]
  have e : ((2 * (at_ (picture u ω w s t)).re : ℝ) : ℂ) = ∑ i ∈ s, (at_ (u i) * (w i * turn (ω i * t)) + conj (at_ (u i)) * conj (w i * turn (ω i * t))) := by
    have : at_ (picture u ω w s t) = ∑ i ∈ s, at_ (u i) * (w i * turn (ω i * t)) := by
      rw [picture, map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
    rw [Finset.sum_add_distrib, ← this]
    simp only [← map_mul]
    rw [← map_sum, ← this, Complex.add_conj]
  rw [e, field, ContinuousLinearMap.sum_apply, Finset.sum_smul, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine norm_sum_le_of_le _ fun i hi => ?_
  set z := w i * turn (ω i * t)
  have z1 : ‖z‖ = 1 := by rw [norm_mul, w1, turn_norm, one_mul]
  have g : ‖b i (U t ψ) - z • U t ψ‖ ≤ y := goes i hi t ht
  have r := Real.le_sqrt_of_sq_le (Anyclocks.back (small i) n z1 g)
  have star : adjoint (at_ (u i) • b i) = conj (at_ (u i)) • adjoint (b i) := star_smul _ _
  have split : (at_ (u i) • b i + adjoint (at_ (u i) • b i)) (U t ψ) - (at_ (u i) * z + conj (at_ (u i)) * conj z) • U t ψ = at_ (u i) • (b i (U t ψ) - z • U t ψ) + conj (at_ (u i)) • (adjoint (b i) (U t ψ) - conj z • U t ψ) := by
    rw [star, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, smul_sub, smul_sub, smul_smul, smul_smul, add_smul]
    abel
  rw [split]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, RCLike.norm_conj, ← mul_add]
  exact mul_le_mul_of_nonneg_left (add_le_add g r) (norm_nonneg _)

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

/-- **Every state of a field that never changes and has enough quanta is a mixture of histories in which every wave goes on.** The room can have any shape, and the frequencies can be anything. The rest of the universe can be anything with any law. Except with a chance of at most `x ^ 2`, let there be `L` quanta in each of the `n` waves of `s`, with `L ≥ 4 n / x ^ 3`. Then `Φ` is a mixture of histories that follow the law for ever. In each of them every wave of `s` has at all times the position where a wave of its frequency has to be, up to `x`. -/
theorem any_room [DecidableEq κ] (R : ℝ → W ≃ₗᵢ[ℂ] W) (s : Finset κ) {Φ : Field κ W} (one : ‖Φ‖ = 1) (rest : ∀ t, ∃ p : ℂ, law f R t Φ = p • Φ) {L : ℕ} (hL : L ≠ 0) {x : ℝ} (x0 : 0 < x) (x1 : x ≤ 1) (many : 4 * s.card / x ^ 3 ≤ L) (quanta : 1 - x ^ 2 ≤ ‖take (all s L) Φ‖ ^ 2) :
    Anyclocks.Mixture (law f R) Set.univ hand (fun k => -f k) s L Φ x (2 * x) := by
  have := (waves f R).histories le_rfl one le_rfl (fun t _ => by
    obtain ⟨p, hp⟩ := rest t
    have n := congrArg norm hp
    rw [LinearIsometryEquiv.norm_map, norm_smul, one, mul_one] at n
    exact ⟨p, n.symm, by rw [hp, sub_self, norm_zero]⟩) hL x0 x1 many fun Y hY => by
      obtain ⟨q, hq, rfl⟩ := steps hY
      refine quanta.trans (pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
      rw [← tsub_add_cancel_of_le hq, ← take_add]
      exact take_small _ _
  simpa using this

omit [Countable κ] in
theorem all_energy (f : κ → ℝ) (s : Finset κ) (L : ℕ) : energy f (all s L) = L * ∑ k ∈ s, f k := by
  classical
  rw [all]
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, mul_zero]; exact Finsupp.sum_zero_index
  | insert k s hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, energy_add, ih, energy_one]; ring

/-- **The share of the exceptions.** Look at all states of length one with the energy `E`. The share of them that are not such mixtures is at most `(1 - r) / x ^ 2`. Here `r` is the number of independent states with the energy `E` less the energy of the needed quanta, divided by the number of states with the energy `E`. -/
theorem exceptions [DecidableEq κ] (R : ℝ → W ≃ₗᵢ[ℂ] W) (s : Finset κ) {E : ℝ} [FiniteDimensional ℂ (shell (law (W := W) f R) E)] {Ψ : shell (law (W := W) f R) E} (one : ‖Ψ‖ = 1) {L : ℕ} (hL : L ≠ 0) {x : ℝ} (x0 : 0 < x) (x1 : x ≤ 1) (many : 4 * s.card / x ^ 3 ≤ L) :
    share Ψ (fun v => ¬ Anyclocks.Mixture (law (W := W) f R) Set.univ hand (fun k => -f k) s L v x (2 * x)) ≤ (1 - states (law (W := W) f R) (E - L * ∑ k ∈ s, f k) / states (law (W := W) f R) E) / x ^ 2 := by
  have n := nearly_all (c := take (W := W) (all s L)) (ω := -energy f (all s L)) (lower_small _) (lower_full _) (take_ticks R _) one (pow_pos x0 2) (P := fun v => Anyclocks.Mixture (law (W := W) f R) Set.univ hand (fun k => -f k) s L v x (2 * x)) fun v hv v1 hh =>
    any_room R s v1 (fun t => ⟨_, hv t⟩) hL x0 x1 many hh
  rwa [all_energy, ← sub_eq_add_neg] at n

end room

section counters
variable {κ : Type*} [Countable κ] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] {f : κ → ℝ} {E : Type*} [AddCommGroup E] [Module ℂ E]

/-- **A counter takes one quantum out of the field**, at the place `c.1` and at the time `c.2`. It cannot tell from which wave the quantum comes. -/
noncomputable def count (f : κ → ℝ) (u : κ → E) (s : Finset κ) (c : (E →ₗ[ℂ] ℂ) × ℝ) : Field κ W →L[ℂ] Field κ W := ∑ k ∈ s, (c.1 (u k) * turn (-f k * c.2)) • hand k

/-- What a list of counts does to a state. The square of the length of what is left is the chance of all these counts together, up to the efficiency of the counters. -/
noncomputable def counts (f : κ → ℝ) (u : κ → E) (s : Finset κ) : List ((E →ₗ[ℂ] ℂ) × ℝ) → (Field κ W →L[ℂ] Field κ W)
  | [] => 1
  | c :: l => count f u s c * counts f u s l

/-- The value of a classical wave at the places and times of the list, multiplied. -/
noncomputable def values (f : κ → ℝ) (u : κ → E) (s : Finset κ) (w : κ → ℂ) : List ((E →ₗ[ℂ] ℂ) × ℝ) → ℂ
  | [] => 1
  | c :: l => c.1 (picture u (fun k => -f k) w s c.2) * values f u s w l

/-- The largest value that a wave with these strengths can have, multiplied over the list. -/
noncomputable def sizes (u : κ → E) (s : Finset κ) : List ((E →ₗ[ℂ] ℂ) × ℝ) → ℝ
  | [] => 1
  | c :: l => (∑ k ∈ s, ‖c.1 (u k)‖) * sizes u s l

omit [Countable κ] in
theorem sizes_nonneg (u : κ → E) (s : Finset κ) (l : List ((E →ₗ[ℂ] ℂ) × ℝ)) : 0 ≤ sizes u s l := by
  induction l with
  | nil => exact zero_le_one
  | cons c l ih => exact mul_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) ih

theorem count_com (u : κ → E) (s : Finset κ) (c : (E →ₗ[ℂ] ℂ) × ℝ) (k : κ) : Commute (count (W := W) f u s c) (hand k) := by
  refine Commute.sum_left _ _ _ fun i _ => Commute.smul_left ?_ _
  rw [hand_take, hand_take]
  exact take_com _ _

theorem counts_com (u : κ → E) (s : Finset κ) (l : List ((E →ₗ[ℂ] ℂ) × ℝ)) (k : κ) : Commute (counts (W := W) f u s l) (hand k) := by
  induction l with
  | nil => exact Commute.one_left _
  | cons c l ih => exact (count_com u s c k).mul_left ih

theorem count_small (u : κ → E) (s : Finset κ) (c : (E →ₗ[ℂ] ℂ) × ℝ) (v : Field κ W) : ‖count f u s c v‖ ≤ (∑ k ∈ s, ‖c.1 (u k)‖) * ‖v‖ := by
  rw [count, ContinuousLinearMap.sum_apply, Finset.sum_mul]
  refine norm_sum_le_of_le _ fun k _ => ?_
  rw [ContinuousLinearMap.smul_apply, norm_smul, norm_mul, turn_norm, mul_one]
  exact mul_le_mul_of_nonneg_left (Anyclocks.below (swap_small _ _) v) (norm_nonneg _)

theorem counts_small (u : κ → E) (s : Finset κ) (l : List ((E →ₗ[ℂ] ℂ) × ℝ)) (v : Field κ W) : ‖counts f u s l v‖ ≤ sizes u s l * ‖v‖ := by
  induction l with
  | nil => simp [counts, sizes]
  | cons c l ih =>
    refine (count_small u s c _).trans ?_
    rw [sizes, mul_assoc]
    exact mul_le_mul_of_nonneg_left ih (Finset.sum_nonneg fun _ _ => norm_nonneg _)

omit [Countable κ] in
theorem values_small (u : κ → E) (s : Finset κ) {w : κ → ℂ} (w1 : ∀ k, ‖w k‖ = 1) (l : List ((E →ₗ[ℂ] ℂ) × ℝ)) : ‖values f u s w l‖ ≤ sizes u s l := by
  induction l with
  | nil => simp [values, sizes]
  | cons c l ih =>
    rw [values, sizes, norm_mul]
    refine mul_le_mul ?_ ih (norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    rw [picture, map_sum]
    refine norm_sum_le_of_le _ fun k _ => ?_
    rw [map_smul, smul_eq_mul, norm_mul, norm_mul, w1, turn_norm, one_mul, one_mul]

/-- In a history the counts find the values of its classical wave. -/
theorem counts_goes (u : κ → E) {s : Finset κ} {w : κ → ℂ} (w1 : ∀ k, ‖w k‖ = 1) {y : ℝ} {ψ : Field κ W} (goes : ∀ k ∈ s, ‖hand k ψ - w k • ψ‖ ≤ y) (l : List ((E →ₗ[ℂ] ℂ) × ℝ)) : ‖counts f u s l ψ - values f u s w l • ψ‖ ≤ l.length * sizes u s l * y := by
  induction l with
  | nil => simp [counts, values]
  | cons c l ih =>
    have C0 : 0 ≤ ∑ k ∈ s, ‖c.1 (u k)‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have one : ‖count f u s c ψ - c.1 (picture u (fun k => -f k) w s c.2) • ψ‖ ≤ (∑ k ∈ s, ‖c.1 (u k)‖) * y := by
      rw [count, picture, map_sum, ContinuousLinearMap.sum_apply, Finset.sum_smul, ← Finset.sum_sub_distrib, Finset.sum_mul]
      refine norm_sum_le_of_le _ fun k hk => ?_
      have e : ((c.1 (u k) * turn (-f k * c.2)) • hand k) ψ - c.1 ((w k * turn (-f k * c.2)) • u k) • ψ = (c.1 (u k) * turn (-f k * c.2)) • (hand k ψ - w k • ψ) := by
        rw [map_smul, smul_eq_mul, ContinuousLinearMap.smul_apply, smul_sub, smul_smul]
        congr 2
        ring
      rw [e, norm_smul, norm_mul, turn_norm, mul_one]
      exact mul_le_mul_of_nonneg_left (goes k hk) (norm_nonneg _)
    have e : counts f u s (c :: l) ψ - values f u s w (c :: l) • ψ = count f u s c (counts f u s l ψ - values f u s w l • ψ) + values f u s w l • (count f u s c ψ - c.1 (picture u (fun k => -f k) w s c.2) • ψ) := by
      rw [counts, values, ContinuousLinearMap.mul_apply, map_sub, map_smul, smul_sub, smul_smul, mul_comm (values f u s w l)]
      abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have a := (count_small (f := f) u s c (counts f u s l ψ - values f u s w l • ψ)).trans (mul_le_mul_of_nonneg_left ih C0)
    have b : ‖values f u s w l • (count f u s c ψ - c.1 (picture u (fun k => -f k) w s c.2) • ψ)‖ ≤ sizes u s l * ((∑ k ∈ s, ‖c.1 (u k)‖) * y) := by
      rw [norm_smul]
      exact mul_le_mul (values_small u s w1 l) one (norm_nonneg _) (sizes_nonneg u s l)
    rw [sizes, List.length_cons]
    push_cast
    linarith

/-- What is missing: the part of a state with too few quanta. -/
noncomputable def poor (q : κ →₀ ℕ) : Field κ W →L[ℂ] Field κ W := 1 - adjoint (take (W := W) q) * take (W := W) q

theorem poor_norm (q : κ →₀ ℕ) (v : Field κ W) : ‖poor q v‖ ^ 2 = ‖v‖ ^ 2 - ‖take q v‖ ^ 2 := by
  have n : ‖adjoint (take q) (take q v)‖ = ‖take q v‖ := raise_norm (σ := (· + q)) (hσ := add_left_injective q) _
  have x : RCLike.re ⟪v, adjoint (take q) (take q v)⟫_ℂ = ‖take q v‖ ^ 2 := by rw [adjoint_inner_right, inner_self_eq_norm_sq_to_K]; norm_cast
  have := @norm_sub_sq ℂ _ _ _ _ v (adjoint (take q) (take q v))
  rw [x, n] at this
  show ‖v - adjoint (take q) (take q v)‖ ^ 2 = _
  rw [this]
  ring

/-- After a count, `q` quanta are missing at most as often as `q` and the counted one were missing before. -/
theorem poor_hand (q : κ →₀ ℕ) (k : κ) (v : Field κ W) : ‖poor q (hand k v)‖ ≤ ‖poor (q + Finsupp.single k 1) v‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [poor_norm, poor_norm, hand_take, ← ContinuousLinearMap.mul_apply, take_add]
  exact sub_le_sub_right (pow_le_pow_left₀ (norm_nonneg _) (take_small _ v) 2) _

omit [Countable κ] in
theorem all_more {s : Finset κ} {k : κ} (hk : k ∈ s) (m : ℕ) : Finsupp.single k 1 + all s m ≤ all s (m + 1) := by
  classical
  have : all s (m + 1) = ∑ i ∈ s, Finsupp.single i 1 + all s m := by
    rw [all, all, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [← Finsupp.single_add, add_comm]
  rw [this]
  exact add_le_add_right (Finset.single_le_sum (f := fun i => (Finsupp.single i 1 : κ →₀ ℕ)) (fun _ _ => zero_le _) hk) _

theorem poor_counts (u : κ → E) {s : Finset κ} {Φ : Field κ W} {η : ℝ} (l : List ((E →ₗ[ℂ] ℂ) × ℝ)) : ∀ q : κ →₀ ℕ, (∀ q' ≤ q + all s l.length, ‖poor q' Φ‖ ≤ η) → ‖poor q (counts f u s l Φ)‖ ≤ sizes u s l * η := by
  induction l with
  | nil => intro q h; simpa [counts, sizes, all] using h q (by simp [all])
  | cons c l ih =>
    intro q h
    rw [counts, ContinuousLinearMap.mul_apply, count, ContinuousLinearMap.sum_apply, map_sum, sizes, mul_assoc, Finset.sum_mul]
    refine norm_sum_le_of_le _ fun k hk => ?_
    rw [ContinuousLinearMap.smul_apply, map_smul, norm_smul, norm_mul, turn_norm, mul_one]
    refine mul_le_mul_of_nonneg_left ((poor_hand q k _).trans (ih _ fun q' hq' => h q' (hq'.trans ?_))) (norm_nonneg _)
    rw [add_assoc, List.length_cons]
    exact add_le_add_left (all_more hk _) q

/-- **For counters of quanta, a state that never changes is a classical wave that moves, picked at random.** Take the state `Φ` of `any_room`, with `L + N` quanta in each wave of `s` except with a chance of at most `x ^ 2`. There is one finite family of classical waves with weights that belongs to `Φ`. Take any list of at most `N` counts, at any places and times. The chance of all these counts together is the average, over the family, of the product of the squared values of the wave at these places and times, up to `(2 N + 3) x` in units of the largest value. So counts at two places and times are connected in the way in which a moving wave connects them. -/
theorem counters [DecidableEq κ] (R : ℝ → W ≃ₗᵢ[ℂ] W) (s : Finset κ) (u : κ → E) {Φ : Field κ W} (one : ‖Φ‖ = 1) (rest : ∀ t, ∃ p : ℂ, law f R t Φ = p • Φ) {L : ℕ} (N : ℕ) (hL : L ≠ 0) {x : ℝ} (x0 : 0 < x) (x1 : x ≤ 1) (many : 4 * s.card / x ^ 3 ≤ L) (quanta : 1 - x ^ 2 ≤ ‖take (all s (L + N)) Φ‖ ^ 2) :
    ∃ (J : Type) (_ : Fintype J) (c : J → ℝ) (w : J → κ → ℂ), (∀ j, 0 ≤ c j) ∧ (∀ j k, ‖w j k‖ = 1) ∧ ∑ j, c j ≤ 1 ∧ 1 - 2 * x ≤ ∑ j, c j ∧
      ∀ l : List ((E →ₗ[ℂ] ℂ) × ℝ), l.length ≤ N → |‖counts f u s l Φ‖ ^ 2 - ∑ j, c j * ‖values f u s (w j) l‖ ^ 2| ≤ (2 * N + 3) * x * sizes u s l ^ 2 := by
  have grow : ∀ {m n : ℕ}, m ≤ n → all s m ≤ all s n := fun mn => Finset.sum_le_sum fun k _ => Finsupp.single_le_single.mpr mn
  have less : ∀ {q q' : κ →₀ ℕ}, q ≤ q' → ‖take q' Φ‖ ≤ ‖take q Φ‖ := fun {q q'} h => by
    rw [← tsub_add_cancel_of_le h, ← take_add]
    exact take_small _ _
  obtain ⟨J, i, c, ψ, w, c0, n1, w1, up, low, goes, -, pairs⟩ := any_room R s one rest hL x0 x1 many (quanta.trans (pow_le_pow_left₀ (norm_nonneg _) (less (grow (Nat.le_add_right L N))) 2))
  refine ⟨J, i, c, w, c0, w1, up, low, fun l hl => ?_⟩
  set X := counts (W := W) f u s l
  set C := sizes u s l
  have C0 : 0 ≤ C := sizes_nonneg u s l
  have XC : ‖X‖ ≤ C := ContinuousLinearMap.opNorm_le_bound _ C0 fun v => counts_small u s l v
  -- the histories at the time zero, brought back by the law
  have g : ∀ j, ∀ k ∈ s, ‖hand k (law f R 0 (ψ j)) - w j k • law f R 0 (ψ j)‖ ≤ x := fun j k hk => by
    have := goes j k hk 0 (Set.mem_univ _)
    rwa [mul_zero, show turn 0 = 1 by simp [turn], mul_one] at this
  have n : ∀ j, ‖law f R 0 (ψ j)‖ = 1 := fun j => by rw [LinearIsometryEquiv.norm_map, n1]
  have com : ∀ k ∈ s, X * hand k = hand k * X := fun k _ => (counts_com u s l k).eq
  have miss : ∀ Y, Word hand L s Y → ‖X Φ‖ ^ 2 - (C * x) ^ 2 ≤ ‖Y (X Φ)‖ ^ 2 := fun Y hY => by
    obtain ⟨q, hq, rfl⟩ := steps hY
    have p := poor_counts (f := f) u (s := s) (Φ := Φ) (η := x) l q fun q' hq' => by
      refine le_of_sq_le_sq ?_ x0.le
      rw [poor_norm, one, one_pow]
      have b : q' ≤ all s (L + N) := hq'.trans ((add_le_add hq (grow hl)).trans (le_of_eq (by
        rw [all, all, all, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => (Finsupp.single_add _ _ _).symm)))
      have := quanta.trans (pow_le_pow_left₀ (norm_nonneg _) (less b) 2)
      linarith
    have := pow_le_pow_left₀ (norm_nonneg _) p 2
    rw [poor_norm] at this
    linarith
  have a := pairs 0 (Set.mem_univ _) X X com com (C * x) (by positivity) miss
  have re : ∀ v : Field κ W, ⟪X v, X v⟫_ℂ = ((‖X v‖ ^ 2 : ℝ) : ℂ) := fun v => by rw [inner_self_eq_norm_sq_to_K]; norm_cast
  simp only [re] at a
  rw [show ∑ j, (c j : ℂ) * ((‖X (law f R 0 (ψ j))‖ ^ 2 : ℝ) : ℂ) - ((‖X Φ‖ ^ 2 : ℝ) : ℂ) = ((∑ j, c j * ‖X (law f R 0 (ψ j))‖ ^ 2 - ‖X Φ‖ ^ 2 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real, Real.norm_eq_abs] at a
  have each : ∀ j, |‖X (law f R 0 (ψ j))‖ ^ 2 - ‖values f u s (w j) l‖ ^ 2| ≤ 2 * N * x * C ^ 2 := fun j => by
    have h := counts_goes (f := f) u (w1 j) (g j) l
    have v := values_small (f := f) u s (w1 j) l
    have b := counts_small (f := f) u s l (law f R 0 (ψ j))
    rw [n, mul_one] at b
    have d := (abs_norm_sub_norm_le (X (law f R 0 (ψ j))) (values f u s (w j) l • law f R 0 (ψ j))).trans h
    rw [norm_smul, n, mul_one] at d
    have lN : (l.length : ℝ) ≤ N := by exact_mod_cast hl
    have d' : |‖X (law f R 0 (ψ j))‖ - ‖values f u s (w j) l‖| ≤ N * C * x := d.trans (by gcongr)
    rw [sq_sub_sq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖X (law f R 0 (ψ j))‖ + ‖values f u s (w j) l‖)]
    calc _ ≤ (C + C) * (N * C * x) := mul_le_mul (add_le_add b v) d' (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have sum : |∑ j, c j * ‖X (law f R 0 (ψ j))‖ ^ 2 - ∑ j, c j * ‖values f u s (w j) l‖ ^ 2| ≤ 2 * N * x * C ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ j, c j * (2 * N * x * C ^ 2) := Finset.sum_le_sum fun j _ => by rw [← mul_sub, abs_mul, abs_of_nonneg (c0 j)]; exact mul_le_mul_of_nonneg_left (each j) (c0 j)
      _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_of_le_one_left (by positivity) up
  have b : (2 * x * ‖X‖ + C * x) * ‖X‖ ≤ 3 * x * C ^ 2 := by
    calc _ ≤ (2 * x * C + C * x) * C := by gcongr
      _ = _ := by ring
  have tri := abs_sub_le (‖X Φ‖ ^ 2) (∑ j, c j * ‖X (law f R 0 (ψ j))‖ ^ 2) (∑ j, c j * ‖values f u s (w j) l‖ ^ 2)
  rw [abs_sub_comm] at a
  linarith

end counters

section count
variable {κ : Type*} [Fintype κ] [DecidableEq κ] {f : κ → ℝ} {E : ℝ}
open Finset

/-- The patterns of quanta with an energy of at most `E`. -/
noncomputable def under (f : κ → ℝ) (E : ℝ) : Finset (κ → ℕ) := {n ∈ Fintype.piFinset fun k => range (⌊E / f k⌋₊ + 1) | ∑ k, f k * n k ≤ E}

theorem mem_under (pos : ∀ k, 0 < f k) {n : κ → ℕ} : n ∈ under f E ↔ ∑ k, f k * n k ≤ E := by
  rw [under, mem_filter, Fintype.mem_piFinset]
  refine ⟨fun h => h.2, fun h => ⟨fun k => mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor ?_)), h⟩⟩
  have a := single_le_sum (f := fun k => f k * n k) (fun k _ => mul_nonneg (pos k).le (Nat.cast_nonneg _)) (mem_univ k)
  rw [le_div_iff₀ (pos k), mul_comm]
  exact a.trans h

/-- **Few patterns lack quanta in one wave.** Halve all numbers of quanta and leave out the wave `k`. At most `L 2 ^ d` patterns with fewer than `L` quanta in this wave lead to the same result, if there are `d` waves. The result has at most half of the energy. So the other half can be put into the wave `k`, in many ways. -/
theorem lacking (pos : ∀ k, 0 < f k) (E0 : 0 < E) (k : κ) (L : ℕ) : (#{n ∈ under f E | n k < L} : ℝ) * E ≤ L * 2 ^ (Fintype.card κ + 1) * f k * #(under f E) := by
  set H : Finset (κ → ℕ) := {n ∈ under f (E / 2) | n k = 0} with hH
  have cut : ∀ (n : κ → ℕ) (r : ℕ), ∑ j, f j * (Function.update n k r j : ℕ) = f k * r + ∑ j ∈ univ.erase k, f j * n j := fun n r => by
    rw [← add_sum_erase univ _ (mem_univ k), Function.update_self]
    exact congrArg _ (sum_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)])
  have first : #{n ∈ under f E | n k < L} ≤ #H * (2 ^ Fintype.card κ * L) := by
    have : #(H ×ˢ ((Fintype.piFinset fun _ : κ => range 2) ×ˢ range L)) = #H * (2 ^ Fintype.card κ * L) := by
      rw [card_product, card_product, Fintype.card_piFinset, card_range]
      simp
    rw [← this]
    refine card_le_card_of_injOn (fun n => (Function.update (fun j => n j / 2) k 0, (fun j => n j % 2, n k))) ?_ ?_
    · intro n hn
      obtain ⟨h1, h2⟩ := mem_filter.mp (mem_coe.mp hn)
      rw [mem_under pos] at h1
      refine mem_coe.mpr (mem_product.mpr ⟨mem_filter.mpr ⟨(mem_under pos).mpr ?_, (Function.update_self k 0 fun j => n j / 2 : Function.update (fun j => n j / 2) k 0 k = 0)⟩, mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun j => mem_range.mpr (Nat.mod_lt _ two_pos), mem_range.mpr h2⟩⟩)
      show ∑ j, f j * (Function.update (fun j => n j / 2) k 0 j : ℕ) ≤ E / 2
      rw [cut, Nat.cast_zero, mul_zero, zero_add]
      have a : ∑ j ∈ univ.erase k, f j * ((n j / 2 : ℕ) : ℝ) ≤ ∑ j ∈ univ.erase k, f j * n j / 2 := sum_le_sum fun j _ => by
        have : ((n j / 2 : ℕ) : ℝ) ≤ n j / 2 := Nat.cast_div_le
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left this (pos j).le
      have c : ∑ j ∈ univ.erase k, f j * (n j : ℝ) ≤ ∑ j, f j * (n j : ℝ) := sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun j _ _ => mul_nonneg (pos j).le (Nat.cast_nonneg _)
      rw [← sum_div] at a
      linarith
    · intro n _ n' _ e
      simp only [Prod.mk.injEq] at e
      obtain ⟨e1, e2, e3⟩ := e
      funext j
      by_cases jk : j = k
      · rw [jk, e3]
      · have a := congrFun e1 j
        have c := congrFun e2 j
        rw [Function.update_of_ne jk, Function.update_of_ne jk] at a
        omega
  have second : #H * (⌊E / (2 * f k)⌋₊ + 1) ≤ #(under f E) := by
    have : #(H ×ˢ range (⌊E / (2 * f k)⌋₊ + 1)) = #H * (⌊E / (2 * f k)⌋₊ + 1) := by rw [card_product, card_range]
    rw [← this]
    refine card_le_card_of_injOn (fun y => Function.update y.1 k y.2) ?_ ?_
    · rintro ⟨n, r⟩ hy
      obtain ⟨h1, h2⟩ := mem_product.mp (mem_coe.mp hy)
      obtain ⟨h3, h4⟩ := mem_filter.mp h1
      rw [mem_under pos] at h3
      refine mem_coe.mpr ((mem_under pos).mpr ?_)
      show ∑ j, f j * (Function.update n k r j : ℕ) ≤ E
      rw [cut]
      have a : ∑ j ∈ univ.erase k, f j * (n j : ℝ) ≤ E / 2 := (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun j _ _ => mul_nonneg (pos j).le (Nat.cast_nonneg _)).trans h3
      have c : (r : ℝ) ≤ E / (2 * f k) := (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (mem_range.mp h2))).trans (Nat.floor_le (by have := pos k; positivity))
      rw [le_div_iff₀ (by have := pos k; positivity)] at c
      linarith
    · rintro ⟨n, r⟩ hy ⟨n', r'⟩ hy' e
      have h4 := (mem_filter.mp (mem_product.mp (mem_coe.mp hy)).1).2
      have h4' := (mem_filter.mp (mem_product.mp (mem_coe.mp hy')).1).2
      simp only at e h4 h4'
      have r0 := congrFun e k
      rw [Function.update_self, Function.update_self] at r0
      refine Prod.ext (funext fun j => ?_) r0
      by_cases jk : j = k
      · show n j = n' j
        rw [jk, h4, h4']
      · have := congrFun e j
        rwa [Function.update_of_ne jk, Function.update_of_ne jk] at this
  have fk := pos k
  have a : (#{n ∈ under f E | n k < L} : ℝ) ≤ #H * (2 ^ Fintype.card κ * L) := by exact_mod_cast first
  have c : (#H : ℝ) * (E / (2 * f k)) ≤ #(under f E) := by
    refine le_trans (mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one _).le (Nat.cast_nonneg _)) ?_
    exact_mod_cast second
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)] at c
  calc _ ≤ (#H * (2 ^ Fintype.card κ * L) : ℝ) * E := mul_le_mul_of_nonneg_right a E0.le
    _ = 2 ^ Fintype.card κ * L * (#H * E) := by ring
    _ ≤ 2 ^ Fintype.card κ * L * (#(under f E) * (2 * f k)) := mul_le_mul_of_nonneg_left c (by positivity)
    _ = _ := by rw [pow_succ]; ring

/-- The energies of the patterns, up to `E`. -/
noncomputable def levels (f : κ → ℝ) (E : ℝ) : Finset ℝ := (under f E).image fun n => ∑ k, f k * n k

/-- For a field alone, the number of independent states with one energy is the number of patterns with it. -/
theorem level (pos : ∀ k, 0 < f k) {e : ℝ} (le : e ≤ E) : states (alone f) e = #{n ∈ under f E | ∑ k, f k * n k = e} := by
  have := (as_patterns (w := f) (E := e) (({n ∈ under f E | ∑ k, f k * n k = e} : Finset (κ → ℕ)).map Finsupp.equivFunOnFinite.symm.toEmbedding) fun n => by
    have en : energy f n = ∑ k, f k * n k := by
      rw [energy, Finsupp.sum_fintype _ _ fun i => by simp]
      exact sum_congr rfl fun i _ => mul_comm _ _
    rw [mem_map_equiv, mem_filter, mem_under pos, en]
    exact ⟨fun h => h.2, fun h => ⟨h.trans_le le, h⟩⟩).2
  rwa [card_map] at this

/-- The states that are lost if the energy of `L` quanta in each wave of `s` is taken away are the patterns that lack one of these quanta. -/
theorem lost (pos : ∀ k, 0 < f k) (s : Finset κ) (L : ℕ) {e : ℝ} (le : e ≤ E) : states (alone f) e - states (alone f) (e - L * ∑ k ∈ s, f k) = #{n ∈ under f E | ∑ k, f k * n k = e ∧ ∃ k ∈ s, n k < L} := by
  have d0 : 0 ≤ L * ∑ k ∈ s, f k := mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun k _ => (pos k).le)
  have q : ∑ k, f k * ((if k ∈ s then L else 0 : ℕ) : ℝ) = L * ∑ k ∈ s, f k := by
    rw [mul_sum, ← sum_filter_add_sum_filter_not univ (· ∈ s)]
    rw [sum_congr rfl fun k hk => by rw [if_pos (mem_filter.mp hk).2, mul_comm], sum_congr (s₁ := univ.filter fun k => ¬ k ∈ s) rfl fun k hk => by rw [if_neg (mem_filter.mp hk).2, Nat.cast_zero, mul_zero]]
    simp
  have rest : #{n ∈ under f E | ∑ k, f k * n k = e - L * ∑ k ∈ s, f k} = #{n ∈ under f E | ∑ k, f k * n k = e ∧ ¬ ∃ k ∈ s, n k < L} := by
    refine card_bij' (fun n _ k => n k + if k ∈ s then L else 0) (fun n _ k => n k - if k ∈ s then L else 0) ?_ ?_ ?_ ?_
    · intro n hn
      obtain ⟨-, h2⟩ := mem_filter.mp hn
      have h : ∑ k, f k * ((n k + if k ∈ s then L else 0 : ℕ) : ℝ) = e := by
        simp only [Nat.cast_add, mul_add, sum_add_distrib]
        rw [q, h2, sub_add_cancel]
      refine mem_filter.mpr ⟨(mem_under pos).mpr (h.trans_le le), h, ?_⟩
      push_neg
      intro k hk
      show L ≤ n k + if k ∈ s then L else 0
      rw [if_pos hk]
      exact Nat.le_add_left _ _
    · intro n hn
      obtain ⟨-, h2, h3⟩ := mem_filter.mp hn
      push_neg at h3
      have h : ∑ k, f k * ((n k - if k ∈ s then L else 0 : ℕ) : ℝ) = e - L * ∑ k ∈ s, f k := by
        rw [← h2, ← q, ← sum_sub_distrib]
        refine sum_congr rfl fun k _ => ?_
        rw [Nat.cast_sub, mul_sub]
        split_ifs with hk
        · exact h3 k hk
        · exact Nat.zero_le _
      exact mem_filter.mpr ⟨(mem_under pos).mpr (h.trans_le ((sub_le_self _ d0).trans le)), h⟩
    · intro n _
      funext k
      exact Nat.add_sub_cancel _ _
    · intro n hn
      obtain ⟨-, -, h3⟩ := mem_filter.mp hn
      push_neg at h3
      funext k
      refine Nat.sub_add_cancel ?_
      split_ifs with hk
      · exact h3 k hk
      · exact Nat.zero_le _
  have both := filter_card_add_filter_neg_card_eq_card (s := {n ∈ under f E | ∑ k, f k * n k = e}) fun n => ∃ k ∈ s, n k < L
  rw [filter_filter, filter_filter] at both
  rw [level pos le, level pos ((sub_le_self _ d0).trans le), rest, ← both]
  push_cast
  ring

/-- **In a room of any shape, light moves in nearly every state that never changes.** The room has finitely many waves, with any positive frequencies `f k`, and there is nothing else in the universe. A state that never changes has one energy. Take all energies up to `E`, each with the number of its independent states as its weight. For each energy take all states of length one, and the share of them that are not mixtures of histories in the sense of `any_room`. The average of these shares is at most `L 2 ^ (d + 1) F / (E x ^ 2)`. Here `d` is the number of the waves and `F` the sum of the frequencies of the waves in `s`. So it goes to zero if `E` goes up. -/
theorem nearly_every (pos : ∀ k, 0 < f k) (E0 : 0 < E) (s : Finset κ) [∀ e, FiniteDimensional ℂ (shell (alone f) e)] {Ψ : ∀ e, shell (alone f) e} (one : ∀ e ∈ levels f E, ‖Ψ e‖ = 1) {L : ℕ} (hL : L ≠ 0) {x : ℝ} (x0 : 0 < x) (x1 : x ≤ 1) (many : 4 * s.card / x ^ 3 ≤ L) :
    ∑ e ∈ levels f E, states (alone f) e * share (Ψ e) (fun v => ¬ Anyclocks.Mixture (alone f) Set.univ hand (fun k => -f k) s L v x (2 * x)) ≤
      L * 2 ^ (Fintype.card κ + 1) * (∑ k ∈ s, f k) / (E * x ^ 2) * ∑ e ∈ levels f E, states (alone f) e := by
  have le : ∀ e ∈ levels f E, e ≤ E := fun e he => by
    obtain ⟨n, hn, rfl⟩ := mem_image.mp he
    exact (mem_under pos).mp hn
  have each : ∀ e ∈ levels f E, states (alone f) e * share (Ψ e) (fun v => ¬ Anyclocks.Mixture (alone f) Set.univ hand (fun k => -f k) s L v x (2 * x)) ≤ #{n ∈ {n ∈ under f E | ∃ k ∈ s, n k < L} | ∑ k, f k * n k = e} / x ^ 2 := fun e he => by
    have p : 0 < states (alone f) e := by
      obtain ⟨n, hn, h⟩ := mem_image.mp he
      rw [level pos (le e he)]
      exact_mod_cast card_pos.mpr ⟨n, mem_filter.mpr ⟨hn, h⟩⟩
    refine (mul_le_mul_of_nonneg_left (exceptions (W := ℂ) (f := f) (fun _ => LinearIsometryEquiv.refl ℂ ℂ) s (one e he) hL x0 x1 many) p.le).trans_eq ?_
    rw [← mul_div_assoc, mul_sub, mul_one, mul_div_cancel₀ _ p.ne', lost pos s L (le e he), filter_filter]
    simp only [and_comm]
  refine (sum_le_sum each).trans ?_
  have whole : ∑ e ∈ levels f E, states (alone f) e = #(under f E) := by
    rw [card_eq_sum_card_image fun n => ∑ k, f k * n k, Nat.cast_sum]
    exact sum_congr rfl fun e he => level pos (le e he)
  have part : ∑ e ∈ levels f E, (#{n ∈ {n ∈ under f E | ∃ k ∈ s, n k < L} | ∑ k, f k * n k = e} : ℝ) = #{n ∈ under f E | ∃ k ∈ s, n k < L} := by
    rw [card_eq_sum_card_fiberwise (f := fun n => ∑ k, f k * n k) (t := levels f E) fun n hn => mem_image_of_mem _ (mem_filter.mp hn).1, Nat.cast_sum]
  have union : (#{n ∈ under f E | ∃ k ∈ s, n k < L} : ℝ) ≤ ∑ k ∈ s, (#{n ∈ under f E | n k < L} : ℝ) := by
    have : {n ∈ under f E | ∃ k ∈ s, n k < L} ⊆ s.biUnion fun k => {n ∈ under f E | n k < L} := fun n hn => by
      obtain ⟨h1, k, hk, h2⟩ := mem_filter.mp hn
      exact mem_biUnion.mpr ⟨k, hk, mem_filter.mpr ⟨h1, h2⟩⟩
    exact_mod_cast (card_le_card this).trans card_biUnion_le
  rw [← sum_div, part, whole, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity), mul_sum, sum_mul]
  have key : (#{n ∈ under f E | ∃ k ∈ s, n k < L} : ℝ) * E ≤ ∑ k ∈ s, L * 2 ^ (Fintype.card κ + 1) * f k * #(under f E) := by
    refine (mul_le_mul_of_nonneg_right union E0.le).trans ?_
    rw [sum_mul]
    exact sum_le_sum fun k _ => lacking pos E0 k L
  calc _ = (#{n ∈ under f E | ∃ k ∈ s, n k < L} : ℝ) * E * x ^ 2 := by ring
    _ ≤ (∑ k ∈ s, L * 2 ^ (Fintype.card κ + 1) * f k * #(under f E)) * x ^ 2 := mul_le_mul_of_nonneg_right key (by positivity)
    _ = _ := by rw [sum_mul]

end count

#print axioms turn_moves
#print axioms follows
#print axioms sharp
#print axioms waves
#print axioms steps
#print axioms any_room
#print axioms all_energy
#print axioms exceptions
#print axioms sizes_nonneg
#print axioms count_com
#print axioms counts_com
#print axioms count_small
#print axioms counts_small
#print axioms values_small
#print axioms counts_goes
#print axioms poor_norm
#print axioms poor_hand
#print axioms all_more
#print axioms poor_counts
#print axioms counters
#print axioms mem_under
#print axioms lacking
#print axioms level
#print axioms lost
#print axioms nearly_every
end Anyroom
