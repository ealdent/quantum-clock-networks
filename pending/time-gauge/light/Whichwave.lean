import Friedmann
import Populated
import Countedlight

/- **Which wave has to be asked.** `Friedmann.big_bang` divides one unchanging state of the universe into histories with a big bang, by asking the wave that belongs to the size. Here the same state is divided by asking another wave of the light. This is a good clock as well: it goes on evenly in each history. But in none of these histories does the size ever change. So the histories depend on the clock. The state contains the connection between clocks and things, and only a clock that is connected with the size shows that the size changes. -/
namespace Whichwave
open scoped InnerProductSpace ComplexConjugate
open Overall OneTime Within Unfolds Matched Allwaves Inlight Atomlight Swings Stored Waveclocks Overtones Travels Anyroom ContinuousLinearMap
open Friedmann hiding only_smul
open Accord hiding only shown mean

variable {κ : Type*} [Countable κ] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] {R : ℝ → W ≃ₗᵢ[ℂ] W} {G : ℕ → W} {r : ℝ} {f : κ → ℝ} {k k' : κ} {n₀ : κ →₀ ℕ}

/-- The history in which the wave `k'` points to `z`, found with `L` steps. -/
noncomputable def found (k' : κ) (L : ℕ) (z : ℂ) (Φ : Field κ W) : Field κ W := (((√L)⁻¹ : ℝ) : ℂ) • Within.ask (adjoint (hand (W := W) k')) L z Φ

/-- The law turns each hand evenly. -/
theorem turned (f : κ → ℝ) (R : ℝ → W ≃ₗᵢ[ℂ] W) (k : κ) (t : ℝ) (v : Field κ W) : hand k (law f R t v) = turn (-f k * t) • law f R t (hand k v) := by
  have a := (waves f R).ticks k t (Set.mem_univ t) v
  rw [zero_mul] at a
  exact sub_eq_zero.mp (norm_le_zero_iff.mp a)

/-- A law that leaves a wave alone goes together with putting quanta into it. -/
theorem put_free {k' : κ} (z : f k' = 0) (t : ℝ) (v : Field κ W) : law f R t (adjoint (hand (W := W) k') v) = adjoint (hand k') (law f R t v) := by
  have a : ∀ v, hand k' (law f R t v) = law f R t (hand k' v) := fun v => by rw [turned, z, neg_zero, zero_mul, show turn 0 = 1 by simp [turn], one_smul]
  refine ext_inner_left ℂ fun x => ?_
  have b : (law f R t).symm (hand k' x) = hand k' ((law f R t).symm x) := (law f R t).injective (by rw [LinearIsometryEquiv.apply_symm_apply, ← a, LinearIsometryEquiv.apply_symm_apply])
  rw [adjoint_inner_right, ← LinearIsometryEquiv.inner_map_map (law f R t).symm, LinearIsometryEquiv.symm_apply_apply, adjoint_inner_right, ← LinearIsometryEquiv.inner_map_map (law f R t).symm (hand k' x), LinearIsometryEquiv.symm_apply_apply, b]

theorem found_free {k' : κ} (z : f k' = 0) (t : ℝ) (L : ℕ) (w : ℂ) (v : Field κ W) : law f R t (found k' L w v) = found k' L w (law f R t v) := by
  have p : ∀ l : ℕ, ∀ v : Field κ W, law f R t ((adjoint (hand (W := W) k') ^ l) v) = (adjoint (hand (W := W) k') ^ l) (law f R t v) := fun l => by
    induction l with
    | zero => intro v; rfl
    | succ l ih => intro v; rw [pow_succ, ContinuousLinearMap.mul_apply, ih, put_free z, ContinuousLinearMap.mul_apply]
  rw [found, found, map_smul, Within.ask, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, map_smul, ContinuousLinearMap.sum_apply, ContinuousLinearMap.sum_apply, map_sum]
  congr 2
  exact Finset.sum_congr rfl fun l _ => by rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, map_smul, p]

omit [CompleteSpace W] in
/-- In the state with a big bang, the quanta of the wave `k` and the level of the size belong together. So a law that turns only these two only multiplies the state by a number. -/
theorem balanced [DecidableEq κ] (h : Sizes R G r) (M K : ℕ) (t : ℝ) : law (fun i => if i = k then 2 else 0) R t (burst G k n₀ M K) = turn ((2 * M + r - energy (fun i => if i = k then 2 else 0) n₀) * t) • burst G k n₀ M K := by
  rw [burst, map_smul, map_sum, smul_comm]
  congr 1
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [term, Atomlight.law_only, h.turns, energy_add, energy_one, if_pos rfl, Friedmann.only_smul, smul_smul, ← turn_add]
  congr 2
  push_cast
  ring

/-- **In these histories the size does not swing at all.** -/
theorem stands [DecidableEq κ] (h : Sizes R G r) (other : k' ≠ k) (M K C L : ℕ) (z : ℂ) (t : ℝ) : mean (square G C) (law f R t (found k' L z (burst G k n₀ M K))) = mean (stay G C) (found k' L z (burst G k n₀ M K)) := by
  set χ := found k' L z (burst G k n₀ M K) with hχ
  have e : law (fun i => if i = k then 2 else 0) R (Real.pi / 2) χ = turn ((2 * M + r - energy (fun i => if i = k then 2 else 0) n₀) * (Real.pi / 2)) • χ := by
    rw [hχ, found_free (f := fun i => if i = k then 2 else 0) (if_neg other), balanced h, found, found, map_smul, smul_comm]
  have g := Friedmann.later (f := fun i => if i = k then 2 else 0) (v := χ) (grow G C) _ (Real.pi / 2) (h.grow_ticks C (Real.pi / 2))
  rw [e, show turn (-2 * (Real.pi / 2)) = -1 by rw [show -2 * (Real.pi / 2) = -Real.pi by ring, turn]; push_cast; rw [neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num] at g
  have s : ∀ (p : ℂ), ‖p‖ = 1 → mean (grow G C) (p • χ) = mean (grow G C) χ := fun p hp => by
    rw [mean, mean, map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, mul_comm (conj p), Complex.mul_conj, Complex.normSq_eq_norm_sq, hp]
    simp
  rw [s _ (turn_norm _)] at g
  have zero : mean (grow G C) χ = 0 := by linear_combination g / 2
  rw [h.follows, zero, mul_zero]
  simp

section any
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

omit [CompleteSpace V] in
theorem parted {L : ℕ} (L0 : L ≠ 0) (b B : V →L[ℂ] V) (iso : ∀ x y, ⟪b x, b y⟫_ℂ = ⟪x, y⟫_ℂ) (sw : ∀ x, B (b x) = b (B x)) (v : V) :
    ∑ j : Fin L, ⟪(((√L)⁻¹ : ℝ) : ℂ) • Within.ask b L (Instants.mark L ^ (j : ℕ)) v, B ((((√L)⁻¹ : ℝ) : ℂ) • Within.ask b L (Instants.mark L ^ (j : ℕ)) v)⟫_ℂ = ⟪v, B v⟫_ℂ := by
  have c0 : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero L0
  have q : conj (((√(L : ℝ))⁻¹ : ℝ) : ℂ) * (((√(L : ℝ))⁻¹ : ℝ) : ℂ) = ((L : ℝ) : ℂ)⁻¹ := by
    rw [Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt c0.le, Complex.ofReal_inv]
  have p : ∀ l : ℕ, ⟪(b ^ l) v, B ((b ^ l) v)⟫_ℂ = ⟪v, B v⟫_ℂ := fun l => by
    induction l with
    | zero => rfl
    | succ l ih => rw [pow_succ', ContinuousLinearMap.mul_apply, sw, iso, ih]
  simp_rw [map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, q]
  rw [← Finset.mul_sum, Within.asks L0, Finset.sum_congr rfl fun l _ => p l, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc, Complex.ofReal_natCast, inv_mul_cancel₀ (by exact_mod_cast L0), one_mul]

omit [CompleteSpace V] in
theorem pointed (m : ℕ) (a b : V →L[ℂ] V) (less : ‖a‖ ≤ 1) (iso : ∀ x, ‖b x‖ = ‖x‖) (back : ∀ x, a (b x) = x) {z : ℂ} (hz : ‖z‖ = 1) (v : V) :
    ‖a ((((√(m + 1 : ℕ))⁻¹ : ℝ) : ℂ) • Within.ask b (m + 1) z v) - conj z • ((((√(m + 1 : ℕ))⁻¹ : ℝ) : ℂ) • Within.ask b (m + 1) z v)‖ ≤ 2 / (m + 1 : ℕ) * ‖v‖ := by
  have c0 : (0 : ℝ) < (m + 1 : ℕ) := by exact_mod_cast m.succ_pos
  have bn : ∀ l : ℕ, ‖(b ^ l) v‖ = ‖v‖ := fun l => by
    induction l with
    | zero => rfl
    | succ l ih => rw [pow_succ', ContinuousLinearMap.mul_apply, iso, ih]
  set c : ℂ := (((√(m + 1 : ℕ))⁻¹ : ℝ) : ℂ) with hc
  have fe : c • Within.ask b (m + 1) z v = (c * c) • ∑ l ∈ Finset.range (m + 1), conj z ^ l • (b ^ l) v := by
    rw [Within.ask, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply, smul_smul]
    rfl
  have d : a (c • Within.ask b (m + 1) z v) - conj z • (c • Within.ask b (m + 1) z v) = (c * c) • (a v - conj z ^ (m + 1) • (b ^ m) v) := by
    rw [fe, map_smul, smul_comm (conj z), ← smul_sub, map_sum, Finset.sum_range_succ', Finset.sum_range_succ, smul_add, Finset.smul_sum]
    congr 1
    rw [Finset.sum_congr rfl fun l _ => show a (conj z ^ (l + 1) • (b ^ (l + 1)) v) = conj z • conj z ^ l • (b ^ l) v by rw [map_smul, pow_succ' b, ContinuousLinearMap.mul_apply, back, smul_smul, pow_succ']]
    rw [pow_zero, one_smul, pow_zero, ContinuousLinearMap.one_apply, smul_smul, ← pow_succ']
    abel
  have cc : ‖c * c‖ = ((m + 1 : ℕ) : ℝ)⁻¹ := by
    rw [hc, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt c0.le, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have n : ‖a v - conj z ^ (m + 1) • (b ^ m) v‖ ≤ 2 * ‖v‖ := by
    refine (norm_sub_le _ _).trans ?_
    have e := (a.le_of_opNorm_le less v).trans (one_mul _).le
    rw [norm_smul, norm_pow, RCLike.norm_conj, hz, one_pow, one_mul, bn]
    linarith
  rw [d, norm_smul, cc]
  calc ((m + 1 : ℕ) : ℝ)⁻¹ * ‖a v - conj z ^ (m + 1) • (b ^ m) v‖ ≤ ((m + 1 : ℕ) : ℝ)⁻¹ * (2 * ‖v‖) := by gcongr
    _ = 2 / (m + 1 : ℕ) * ‖v‖ := by ring

end any

/-- The histories together give the state, for everything that stands beside the light. -/
theorem together {L : ℕ} (L0 : L ≠ 0) (k' : κ) (A : W →L[ℂ] W) (v : Field κ W) : ∑ j : Fin L, mean A (found k' L (Instants.mark L ^ (j : ℕ)) v) = mean A v := by
  have iso : ∀ x y : Field κ W, ⟪adjoint (hand (W := W) k') x, adjoint (hand (W := W) k') y⟫_ℂ = ⟪x, y⟫_ℂ := fun x y => by
    rw [adjoint_inner_left, ← ContinuousLinearMap.mul_apply, hand_full, ContinuousLinearMap.one_apply]
  have com : beside (κ := κ) A * adjoint (hand (W := W) k') = adjoint (hand (W := W) k') * beside A := by rw [hand_take]; exact (beside_put _ _).eq
  have h := parted (V := Field κ W) L0 (adjoint (hand k')) (beside A) iso (fun x => DFunLike.congr_fun com x) v
  simp only [mean, found]
  exact h

/-- In each history the wave `k'` points in one direction, up to `2 / L`, and it turns evenly for ever. A history has the length `1 / √L` here, so compared with this length the error is `2 / √L`. -/
theorem goes_on {L : ℕ} (L0 : L ≠ 0) (f : κ → ℝ) (R : ℝ → W ≃ₗᵢ[ℂ] W) (k' : κ) {z : ℂ} (hz : ‖z‖ = 1) (t : ℝ) (v : Field κ W) :
    ‖hand k' (law f R t (found k' L z v)) - (conj z * turn (-f k' * t)) • law f R t (found k' L z v)‖ ≤ 2 / L * ‖v‖ := by
  have g : hand k' (law f R t (found k' L z v)) - (conj z * turn (-f k' * t)) • law f R t (found k' L z v) = turn (-f k' * t) • law f R t (hand k' (found k' L z v) - conj z • found k' L z v) := by
    rw [turned, map_sub, map_smul, smul_sub, smul_smul, mul_comm (conj z)]
  rw [g, norm_smul, turn_norm, one_mul, LinearIsometryEquiv.norm_map]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero L0
  have iso : ∀ x : Field κ W, ‖adjoint (hand (W := W) k') x‖ = ‖x‖ := fun x => by rw [hand_take, put_norm]
  have back : ∀ x : Field κ W, hand k' (adjoint (hand (W := W) k') x) = x := fun x => by rw [← ContinuousLinearMap.mul_apply, hand_full, ContinuousLinearMap.one_apply]
  have h := pointed (V := Field κ W) m (hand k') (adjoint (hand k')) (Counters.hand_less k') iso back hz v
  simp only [found]
  exact h

/-- **The histories depend on the clock.** The state is the one of `Friedmann.big_bang`: it never changes, and if the wave `k` is asked, it is made up of histories in which the size swings between zero and its largest value. If any other wave `k'` is asked, the same state is made up of `L` histories in which this wave goes on evenly, with an error as small as one likes, and in every one of them the mean squared size keeps its value for ever. -/
theorem other_wave [DecidableEq κ] (h : Sizes R G r) (other : k' ≠ k) (M C : ℕ) {K : ℕ} (K0 : K ≠ 0) {L : ℕ} (L0 : L ≠ 0) :
    ∃ χ : Fin L → Field κ W, (∀ A : W →L[ℂ] W, ∑ j, mean A (χ j) = mean A (burst G k n₀ M K)) ∧
      (∀ j t, ‖hand k' (law f R t (χ j)) - (conj (Instants.mark L ^ (j : ℕ)) * turn (-f k' * t)) • law f R t (χ j)‖ ≤ 2 / L) ∧
      ∀ j t, mean (square G C) (law f R t (χ j)) = mean (stay G C) (χ j) :=
  ⟨fun j => found k' L (Instants.mark L ^ (j : ℕ)) (burst G k n₀ M K), fun A => together L0 k' A _,
    fun j t => by simpa [burst_one h.apart M K0] using goes_on L0 f R k' (z := Instants.mark L ^ (j : ℕ)) (by rw [norm_pow, Instants.mark_norm, one_pow]) t (burst G k n₀ M K),
    fun j t => stands h other M K C L _ t⟩

#print axioms turned
#print axioms put_free
#print axioms found_free
#print axioms balanced
#print axioms stands
#print axioms parted
#print axioms pointed
#print axioms together
#print axioms goes_on
#print axioms other_wave
end Whichwave
