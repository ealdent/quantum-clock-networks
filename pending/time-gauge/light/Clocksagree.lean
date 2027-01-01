import Commonhands

/- **Two strong waves are asked together, and everything else follows Schrödinger's equation with both.** Two waves have the frequencies `f` and `g`. The rest of the world is anything with a law `R` of its own, as in `Anyrest`, and each wave acts on it by a bounded quantity. The state of all of it has one exact energy, so it never changes (`Both`). Both waves are asked for a block of numbers of quanta and for a phase, like for the hands of two clocks. These answers exclude each other (`exclusive_hands`).

Let both hands go on together, each at the rate of its wave. Then the rest goes on by Schrödinger's equation in both classical waves, with one solution for each place of the hands at the start (`common_time`). The squares of all errors add up to at most `t ^ 2` times a number that does not depend on `t` and goes to zero if single quanta get weak (`common_small`). For each fixed time `t` this bound goes to zero if single quanta get weak. For fixed strengths it grows with `t`. The hands come back to the same place only after a time that is a multiple of both rounds, so the time need not lie within one round.

The chance to find the hands at two places is the same as the chance to find them at the places they have after both have gone on for the same time (`agree`). So **if the hands are tied to each other, they stay tied**. This does not say that they are tied. In many states with one exact energy all pairs of places are equally likely, and then `agree` says nothing. For each time `t` the answers of `common_time` belong to another question, in which both hands are turned on by this time. How the answers of one question form stories is the subject of `Tiedclocks`. -/
namespace Clocksagree
open ContinuousLinearMap MeasureTheory Blocks Blockforce Anyrest Restmoves Commonhands
open OneTime (turn turn_norm turn_add)
open Wavedial (turn_conj turn_zero)
open scoped ComplexConjugate InnerProductSpace

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

/-- **The answer "block `c`, hand at the angle `α`"** of one wave, as a state of the wave. -/
noncomputable def hand (c L : ℕ) (α : ℝ) (n : ℕ) : ℂ := if n ∈ block c L then (((√(L : ℝ))⁻¹ : ℝ) : ℂ) * turn (-(n * α)) else 0

/-- **The `L` places of a hand in one block exclude each other**, also after they have all gone on by the same angle. -/
theorem exclusive_hands {c L p p' : ℕ} (hp : p < L) (hp' : p' < L) (α : ℝ) : ∑ n ∈ block c L, conj (hand c L (angle L p + α) n) * hand c L (angle L p' + α) n = if p = p' then 1 else 0 := by
  rw [← exclusive (c := c) hp hp']
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [hand, hand, mark, mark, if_pos hn, if_pos hn, if_pos hn, if_pos hn, map_mul, map_mul, turn_conj, turn_conj]
  have e : ∀ x y : ℝ, turn (-(-(n * (x + α)))) * turn (-(n * (y + α))) = turn (-(-(n * x))) * turn (-(n * y)) := fun x y => by
    rw [← turn_add, ← turn_add]
    congr 1
    ring
  linear_combination conj (((√(L : ℝ))⁻¹ : ℝ) : ℂ) * (((√(L : ℝ))⁻¹ : ℝ) : ℂ) * e (angle L p) (angle L p')

omit [CompleteSpace W] in
theorem shown_hands (c L e M : ℕ) (φ : ℕ → ℕ → W) (α β : ℝ) : shown c L e M φ α β = ∑ m ∈ block c L, ∑ n ∈ block e M, (conj (hand c L α m) * conj (hand e M β n)) • φ m n := by
  rw [shown, pair_sum, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [hand, hand, if_pos hm, if_pos hn, map_mul, map_mul, turn_conj, turn_conj, neg_neg, neg_neg, Complex.conj_ofReal, Complex.conj_ofReal, turn_add, smul_smul, smul_smul]
  congr 1
  ring

omit [CompleteSpace W] in
/-- The chances of all places of both hands, in one block of each wave. -/
theorem shown_whole (c L e M : ℕ) (φ : ℕ → ℕ → W) (α β : ℝ) : ∑ p ∈ Finset.range L, ∑ q ∈ Finset.range M, ‖shown c L e M φ (angle L p + α) (angle M q + β)‖ ^ 2 = ∑ m ∈ block c L, ∑ n ∈ block e M, ‖φ m n‖ ^ 2 := by
  have v : ∀ (q : ℕ) (x : ℝ), (((√(M : ℝ))⁻¹ : ℝ) : ℂ) • view c L (fun m => view e M (φ m) (angle M q + β)) x = view c L (fun m => (((√(M : ℝ))⁻¹ : ℝ) : ℂ) • view e M (φ m) (angle M q + β)) x := fun q x => by
    rw [view, view, Finset.smul_sum]
    exact Finset.sum_congr rfl fun m _ => smul_comm _ _ _
  rw [Finset.sum_comm]
  simp only [shown, pair, v, marks_whole]
  rw [Finset.sum_comm]
  simp only [marks_whole]

omit [CompleteSpace W] in
/-- All chances together are at most one, for any finite number of blocks. -/
theorem shown_most {φ : ℕ → ℕ → W} (one : HasSum (fun p : ℕ × ℕ => ‖φ p.1 p.2‖ ^ 2) 1) (s L s' M I J : ℕ) (α β : ℝ) :
    ∑ i ∈ Finset.range I, ∑ j ∈ Finset.range J, ∑ p ∈ Finset.range (size s L i), ∑ q ∈ Finset.range (size s' M j), ‖shown (start s L i) (size s L i) (start s' M j) (size s' M j) φ (angle (size s L i) p + α) (angle (size s' M j) q + β)‖ ^ 2 ≤ 1 := by
  simp only [shown_whole]
  have a : ∀ i, ∑ j ∈ Finset.range J, ∑ m ∈ block (start s L i) (size s L i), ∑ n ∈ block (start s' M j) (size s' M j), ‖φ m n‖ ^ 2 = ∑ m ∈ block (start s L i) (size s L i), ∑ n ∈ Finset.range (start s' M J), ‖φ m n‖ ^ 2 := fun i => by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun m _ => blocks_sum s' M (fun n => ‖φ m n‖ ^ 2) J
  simp only [a]
  rw [blocks_sum s L (fun m => ∑ n ∈ Finset.range (start s' M J), ‖φ m n‖ ^ 2) I, ← Finset.sum_product']
  exact sum_le_hasSum _ (fun _ _ => sq_nonneg _) one

/-- Errors that are mean values over the time, for finitely many blocks and places. -/
theorem gather {F : ℕ → ℕ → ℕ → ℕ → ℝ → ℝ} (Fc : ∀ i j p q, Continuous (F i j p q)) {e : ℕ → ℕ → ℕ → ℕ → ℝ} (e0 : ∀ i j p q, 0 ≤ e i j p q) {t C : ℝ} (t0 : 0 ≤ t) (near : ∀ i j p q, e i j p q ≤ ∫ x in (0 : ℝ)..t, F i j p q x) (P Q : ℕ → ℕ) (I J : ℕ)
    (small : ∀ x, ∑ i ∈ Finset.range I, ∑ j ∈ Finset.range J, ∑ p ∈ Finset.range (P i), ∑ q ∈ Finset.range (Q j), F i j p q x ^ 2 ≤ C) : ∑ i ∈ Finset.range I, ∑ j ∈ Finset.range J, ∑ p ∈ Finset.range (P i), ∑ q ∈ Finset.range (Q j), e i j p q ^ 2 ≤ t ^ 2 * C := by
  have err : ∀ i j p q, e i j p q ^ 2 ≤ t * ∫ x in (0 : ℝ)..t, F i j p q x ^ 2 := fun i j p q => by
    rcases t0.eq_or_lt with rfl | pos
    · have b := near i j p q
      rw [intervalIntegral.integral_same] at b ⊢
      rw [le_antisymm b (e0 i j p q)]
      simp
    · exact (pow_le_pow_left₀ (e0 i j p q) (near i j p q) 2).trans (mean_sq (Fc i j p q) pos)
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => err i j p q).trans ?_
  simp only [← Finset.mul_sum]
  have c4 : ∀ i j p q, Continuous fun x => F i j p q x ^ 2 := fun i j p q => (Fc i j p q).pow 2
  have c3 : ∀ i j p, Continuous fun x => ∑ q ∈ Finset.range (Q j), F i j p q x ^ 2 := fun i j p => continuous_finset_sum _ fun q _ => c4 i j p q
  have c2 : ∀ i j, Continuous fun x => ∑ p ∈ Finset.range (P i), ∑ q ∈ Finset.range (Q j), F i j p q x ^ 2 := fun i j => continuous_finset_sum _ fun p _ => c3 i j p
  have c1 : ∀ i, Continuous fun x => ∑ j ∈ Finset.range J, ∑ p ∈ Finset.range (P i), ∑ q ∈ Finset.range (Q j), F i j p q x ^ 2 := fun i => continuous_finset_sum _ fun j _ => c2 i j
  have c0 : Continuous fun x => ∑ i ∈ Finset.range I, ∑ j ∈ Finset.range J, ∑ p ∈ Finset.range (P i), ∑ q ∈ Finset.range (Q j), F i j p q x ^ 2 := continuous_finset_sum _ fun i _ => c1 i
  have swap : ∑ i ∈ Finset.range I, ∑ j ∈ Finset.range J, ∑ p ∈ Finset.range (P i), ∑ q ∈ Finset.range (Q j), ∫ x in (0 : ℝ)..t, F i j p q x ^ 2 = ∫ x in (0 : ℝ)..t, ∑ i ∈ Finset.range I, ∑ j ∈ Finset.range J, ∑ p ∈ Finset.range (P i), ∑ q ∈ Finset.range (Q j), F i j p q x ^ 2 := by
    rw [intervalIntegral.integral_finset_sum fun i _ => (c1 i).intervalIntegrable _ _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_finset_sum fun j _ => (c2 i j).intervalIntegrable _ _]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [intervalIntegral.integral_finset_sum fun p _ => (c3 i j p).intervalIntegrable _ _]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [intervalIntegral.integral_finset_sum fun q _ => (c4 i j p q).intervalIntegrable _ _]
  rw [swap, pow_two, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ t0
  have most := intervalIntegral.integral_mono_on t0 (c0.intervalIntegrable 0 t) (continuous_const.intervalIntegrable 0 t : IntervalIntegrable (fun _ : ℝ => C) volume 0 t) fun x _ => small x
  rwa [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at most

/-- **The story `ψ` of the rest of the world** for the blocks that begin with `c` and `e` and for the hands that begin at the angles `a` and `b`.
* `begins`: at the start the rest is in the state that the answer leaves.
* `keeps`: its chance stays the same.
* `follows`: it obeys Schrödinger's equation in both classical waves.
* `near`: after the time `t` both hands have gone on, each at the rate of its wave. The state that this answer leaves differs from `ψ t` by at most the sum of all rests until then, up to the turning of its phase. -/
structure Story (f g : ℝ) (R : ℝ → W ≃ₗᵢ[ℂ] W) (A B : W →L[ℂ] W) (E : ℝ) (φ : ℕ → ℕ → W) (c L e M : ℕ) (a b : ℝ) (ψ : ℝ → W) : Prop where
  begins : ψ 0 = shown c L e M φ a b
  keeps : ∀ t, ‖ψ t‖ = ‖ψ 0‖
  follows : Follows f g R A B c e a b ψ
  near : ∀ t, 0 ≤ t → ‖turn (-E * t) • shown c L e M φ (a + f * t) (b + g * t) - ψ t‖ ≤ ∫ s in (0 : ℝ)..t, ‖(((√(L : ℝ))⁻¹ : ℝ) : ℂ) • (((√(M : ℝ))⁻¹ : ℝ) : ℂ) • rests c L e M A B φ (a + f * s) (b + g * s)‖

/-- **One history** for one place of the hands at the start, with the factor for the chance. -/
theorem place_history {f g E : ℝ} {R : ℝ → W ≃ₗᵢ[ℂ] W} (law : Goes R) {A B : W →L[ℂ] W} {φ : ℕ → ℕ → W} (st : Both f g R A B E φ) (c L e M : ℕ) (a b : ℝ) :
    ∃ ψ : ℝ → W, Story f g R A B E φ c L e M a b ψ := by
  obtain ⟨ψ, start, len, sol, near⟩ := pair_history law st c L e M a b
  set u : ℂ := (((√(L : ℝ))⁻¹ : ℝ) : ℂ) with hu
  set v : ℂ := (((√(M : ℝ))⁻¹ : ℝ) : ℂ) with hv
  refine ⟨fun t => u • v • ψ t, ?_, fun t => ?_, fun t => ?_, fun t t0 => ?_⟩
  · show u • v • ψ 0 = _
    rw [start, shown]
  · simp only [norm_smul, len t]
  · have k := ((sol t).const_smul v).const_smul u
    have e : (fun t => (R t).symm (u • v • ψ t)) = u • v • fun t => (R t).symm (ψ t) := funext fun t => by
      rw [map_smul, map_smul]
      rfl
    rw [e]
    refine k.congr_deriv ?_
    simp only [map_smul, ← smul_add]
    rw [smul_comm v (-Complex.I), smul_comm u (-Complex.I)]
  · have e : turn (-E * t) • shown c L e M φ (a + f * t) (b + g * t) - u • v • ψ t = u • v • (turn (-E * t) • pair c L e M φ (a + f * t) (b + g * t) - ψ t) := by
      rw [shown, smul_sub, smul_sub, smul_comm (turn _), smul_comm (turn _)]
    show ‖_ - u • v • ψ t‖ ≤ _
    rw [e, norm_smul, norm_smul]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (near t t0) (norm_nonneg _)) (norm_nonneg _)).trans (le_of_eq ?_)
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [norm_smul, hu, hv]

/-- **The rest of the world along the common course of two hands.** The rest is anything, with any law `R`. The waves act on it by any bounded quantities `A` and `B`. Take *any* state with one exact energy and with the finite means `TA` and `TB` of the numbers of quanta and one more. Choose the numbers `L` and `M` of marks. Then the numbers of quanta of both waves can be cut into blocks such that for each pair of blocks `i`, `j` and each pair of places `p`, `q` of the hands there is *one* solution `ψ i j p q` of Schrödinger's equation for the rest in both classical waves. Let both hands go on from these places, each at the rate of its wave. At every later time `t` the state in which these answers leave the rest is `ψ i j p q t`, up to the turning of its phase. The squares of all errors, in all blocks and at all places together, add up to at most `t ^ 2` times a fixed number, while the squares of all states add up to at most one. For each `t` the answers are those of another question, with the marks turned on by `f t` and `g t`. Nothing here relates the solutions for two different pairs of places. -/
theorem common_time {f g E TA TB : ℝ} {R : ℝ → W ≃ₗᵢ[ℂ] W} (law : Goes R) {A B : W →L[ℂ] W} {φ : ℕ → ℕ → W} (st : Both f g R A B E φ) (meanA : HasSum (fun p : ℕ × ℕ => ((p.1 : ℝ) + 1) * ‖φ p.1 p.2‖ ^ 2) TA) (meanB : HasSum (fun p : ℕ × ℕ => ((p.2 : ℝ) + 1) * ‖φ p.1 p.2‖ ^ 2) TB) {L M : ℕ} (L0 : 0 < L) (M0 : 0 < M) :
    ∃ s s', 0 < s ∧ s ≤ L ∧ 0 < s' ∧ s' ≤ M ∧ ∃ ψ : ℕ → ℕ → ℕ → ℕ → ℝ → W,
      (∀ i j p q, Story f g R A B E φ (start s L i) (size s L i) (start s' M j) (size s' M j) (angle (size s L i) p) (angle (size s' M j) q) (ψ i j p q)) ∧
      ∀ (I J : ℕ) (t : ℝ), 0 ≤ t → ∑ i ∈ Finset.range I, ∑ j ∈ Finset.range J, ∑ p ∈ Finset.range (size s L i), ∑ q ∈ Finset.range (size s' M j),
        ‖turn (-E * t) • shown (start s L i) (size s L i) (start s' M j) (size s' M j) φ (angle (size s L i) p + f * t) (angle (size s' M j) q + g * t) - ψ i j p q t‖ ^ 2 ≤ t ^ 2 * (16 * (‖A‖ ^ 2 * (L + 2 * TA / L) + ‖B‖ ^ 2 * (M + 2 * TB / M))) := by
  have one' : HasSum (fun p : ℕ × ℕ => ‖φ p.2 p.1‖ ^ 2) 1 := (Equiv.prodComm ℕ ℕ).hasSum_iff.mpr st.one
  have mean' : HasSum (fun p : ℕ × ℕ => ((p.1 : ℝ) + 1) * ‖φ p.2 p.1‖ ^ 2) TB := by
    have k := (Equiv.prodComm ℕ ℕ).hasSum_iff (f := fun p : ℕ × ℕ => ((p.2 : ℝ) + 1) * ‖φ p.1 p.2‖ ^ 2) (a := TB)
    exact k.mpr meanB
  obtain ⟨s, s0, sL, cut⟩ := good_cut (side_mean st.one meanA) L0
  obtain ⟨s', s0', sM, cut'⟩ := good_cut (side_mean (φ := fun n m => φ m n) one' mean') M0
  choose ψ story using fun i j p q => place_history law st (start s L i) (size s L i) (start s' M j) (size s' M j) (angle (size s L i) p) (angle (size s' M j) q)
  refine ⟨s, s', s0, sL, s0', sM, ψ, story, fun I J t t0 => ?_⟩
  refine gather (F := fun i j p q x => ‖(((√(size s L i : ℝ))⁻¹ : ℝ) : ℂ) • (((√(size s' M j : ℝ))⁻¹ : ℝ) : ℂ) • rests (start s L i) (size s L i) (start s' M j) (size s' M j) A B φ (angle (size s L i) p + f * x) (angle (size s' M j) q + g * x)‖) (e := fun i j p q => ‖turn (-E * t) • shown (start s L i) (size s L i) (start s' M j) (size s' M j) φ (angle (size s L i) p + f * t) (angle (size s' M j) q + g * t) - ψ i j p q t‖) ?_ ?_ t0 ?_ (size s L) (size s' M) I J ?_
  · exact fun i j p q => (((rests_all _ _ _ _ A B φ _ _ f g).const_smul _).const_smul _).norm
  · exact fun i j p q => norm_nonneg _
  · exact fun i j p q => (story i j p q).near t t0
  · exact fun x => all_sides st.one A B s0 sL s0' sM cut cut' I J (f * x) (g * x)

omit [CompleteSpace W] in
/-- **The chances for the places of the hands are carried along.** So if the hands are tied to each other, they stay tied. If all pairs of places are equally likely, this says nothing. Take the blocks and the solutions of `common_time`, or any others with the error `D ^ 2` at the time `t`. Then the chances to find the two hands at the places `p` and `q` and the chances to find them after both have gone on for the time `t` differ by at most `2 D`, all differences added up. -/
theorem agree {f g E : ℝ} {φ : ℕ → ℕ → W} (one : HasSum (fun p : ℕ × ℕ => ‖φ p.1 p.2‖ ^ 2) 1) (s L s' M I J : ℕ) {ψ : ℕ → ℕ → ℕ → ℕ → ℝ → W} (begins : ∀ i j p q, ψ i j p q 0 = shown (start s L i) (size s L i) (start s' M j) (size s' M j) φ (angle (size s L i) p) (angle (size s' M j) q)) (keeps : ∀ i j p q t, ‖ψ i j p q t‖ = ‖ψ i j p q 0‖) {t D : ℝ} (D0 : 0 ≤ D)
    (near : ∑ i ∈ Finset.range I, ∑ j ∈ Finset.range J, ∑ p ∈ Finset.range (size s L i), ∑ q ∈ Finset.range (size s' M j), ‖turn (-E * t) • shown (start s L i) (size s L i) (start s' M j) (size s' M j) φ (angle (size s L i) p + f * t) (angle (size s' M j) q + g * t) - ψ i j p q t‖ ^ 2 ≤ D ^ 2) :
    ∑ i ∈ Finset.range I, ∑ j ∈ Finset.range J, ∑ p ∈ Finset.range (size s L i), ∑ q ∈ Finset.range (size s' M j), |‖shown (start s L i) (size s L i) (start s' M j) (size s' M j) φ (angle (size s L i) p + f * t) (angle (size s' M j) q + g * t)‖ ^ 2 - ‖shown (start s L i) (size s L i) (start s' M j) (size s' M j) φ (angle (size s L i) p) (angle (size s' M j) q)‖ ^ 2| ≤ 2 * D := by
  have any : ∀ h : ℝ, 0 < h → ∑ i ∈ Finset.range I, ∑ j ∈ Finset.range J, ∑ p ∈ Finset.range (size s L i), ∑ q ∈ Finset.range (size s' M j), |‖shown (start s L i) (size s L i) (start s' M j) (size s' M j) φ (angle (size s L i) p + f * t) (angle (size s' M j) q + g * t)‖ ^ 2 - ‖shown (start s L i) (size s L i) (start s' M j) (size s' M j) φ (angle (size s L i) p) (angle (size s' M j) q)‖ ^ 2| ≤ (2 * h)⁻¹ * D ^ 2 + 2 * h := fun h h0 => by
    have k : ∀ i j p q, |‖shown (start s L i) (size s L i) (start s' M j) (size s' M j) φ (angle (size s L i) p + f * t) (angle (size s' M j) q + g * t)‖ ^ 2 - ‖shown (start s L i) (size s L i) (start s' M j) (size s' M j) φ (angle (size s L i) p) (angle (size s' M j) q)‖ ^ 2| ≤ (2 * h)⁻¹ * ‖turn (-E * t) • shown (start s L i) (size s L i) (start s' M j) (size s' M j) φ (angle (size s L i) p + f * t) (angle (size s' M j) q + g * t) - ψ i j p q t‖ ^ 2 + (h * ‖shown (start s L i) (size s L i) (start s' M j) (size s' M j) φ (angle (size s L i) p + f * t) (angle (size s' M j) q + g * t)‖ ^ 2 + h * ‖shown (start s L i) (size s L i) (start s' M j) (size s' M j) φ (angle (size s L i) p + 0) (angle (size s' M j) q + 0)‖ ^ 2) := fun i j p q => by
      have b := abs_norm_sub_norm_le (turn (-E * t) • shown (start s L i) (size s L i) (start s' M j) (size s' M j) φ (angle (size s L i) p + f * t) (angle (size s' M j) q + g * t)) (ψ i j p q t)
      rw [keeps, begins, norm_smul, turn_norm, one_mul] at b
      rw [add_zero, add_zero]
      generalize ‖turn (-E * t) • shown (start s L i) (size s L i) (start s' M j) (size s' M j) φ (angle (size s L i) p + f * t) (angle (size s' M j) q + g * t) - ψ i j p q t‖ = z at b ⊢
      generalize hx : ‖shown (start s L i) (size s L i) (start s' M j) (size s' M j) φ (angle (size s L i) p + f * t) (angle (size s' M j) q + g * t)‖ = x at b ⊢
      generalize hy : ‖shown (start s L i) (size s L i) (start s' M j) (size s' M j) φ (angle (size s L i) p) (angle (size s' M j) q)‖ = y at b ⊢
      have x0 : 0 ≤ x := hx ▸ norm_nonneg _
      have y0 : 0 ≤ y := hy ▸ norm_nonneg _
      have z0 : 0 ≤ z := (abs_nonneg _).trans b
      have e : |x ^ 2 - y ^ 2| = |x - y| * (x + y) := by rw [show x ^ 2 - y ^ 2 = (x - y) * (x + y) by ring, abs_mul, abs_of_nonneg (add_nonneg x0 y0)]
      have w : (2 * h)⁻¹ * (2 * h) = 1 := inv_mul_cancel₀ (by positivity)
      have q0 : 0 < (2 * h)⁻¹ := by positivity
      rw [e]
      refine (mul_le_mul_of_nonneg_right b (add_nonneg x0 y0)).trans ?_
      have sq := mul_nonneg q0.le (sq_nonneg (z - h * (x + y)))
      have sq' := mul_nonneg h0.le (sq_nonneg (x - y))
      have r : (2 * h)⁻¹ * (z - h * (x + y)) ^ 2 = (2 * h)⁻¹ * z ^ 2 - ((2 * h)⁻¹ * (2 * h)) * (z * (x + y)) + ((2 * h)⁻¹ * (2 * h)) * (h / 2 * (x + y) ^ 2) := by ring
      rw [r, w] at sq
      nlinarith
    refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => k i j p q).trans ?_
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    have a := shown_most one s L s' M I J (f * t) (g * t)
    have b := shown_most one s L s' M I J 0 0
    have c := mul_le_mul_of_nonneg_left near (by positivity : 0 ≤ (2 * h)⁻¹)
    nlinarith
  rcases D0.eq_or_lt with rfl | pos
  · refine le_of_forall_pos_le_add fun h h0 => ?_
    have := any (h / 2) (half_pos h0)
    linarith
  · have := any (D / 2) (half_pos pos)
    have w : (2 * (D / 2))⁻¹ * D ^ 2 = D := by field_simp
    linarith

/-- **Two clocks and the world, for weak quanta.** The two waves act on the rest by `l a` and `k b`, where `l` and `k` are the strengths of their single quanta. `G` and `H` are bounds for the strengths of the waves. Then there are numbers of marks, at least `G / l` and `H / k`, and cuts between the numbers of quanta for which the following is true. For each pair of blocks and each place of both hands at the start there is one story of the rest. After any time `t` the squares of all errors add up to at most `(t ε) ^ 2`, and the chances of the places of the hands have changed by at most `2 t ε`, all changes added up. Here `ε = 8 √(‖a‖ ^ 2 (G + l) l + ‖b‖ ^ 2 (H + k) k)`. For fixed `G` and `H` it goes to zero with `l` and `k`. So for every time `t`, however long, the errors are small if single quanta are weak enough. -/
theorem two_clocks {f g E TA TB l k G H : ℝ} (l0 : 0 < l) (k0 : 0 < k) (G0 : 0 < G) (H0 : 0 < H) {R : ℝ → W ≃ₗᵢ[ℂ] W} (law : Goes R) {a b : W →L[ℂ] W} {φ : ℕ → ℕ → W} (st : Both f g R ((l : ℂ) • a) ((k : ℂ) • b) E φ) (meanA : HasSum (fun p : ℕ × ℕ => ((p.1 : ℝ) + 1) * ‖φ p.1 p.2‖ ^ 2) TA) (meanB : HasSum (fun p : ℕ × ℕ => ((p.2 : ℝ) + 1) * ‖φ p.1 p.2‖ ^ 2) TB) (strongA : l ^ 2 * TA ≤ G ^ 2) (strongB : k ^ 2 * TB ≤ H ^ 2) :
    ∃ L M s s' : ℕ, G / l ≤ L ∧ H / k ≤ M ∧ 0 < s ∧ s ≤ L ∧ 0 < s' ∧ s' ≤ M ∧ ∃ ψ : ℕ → ℕ → ℕ → ℕ → ℝ → W,
      (∀ i j p q, Story f g R ((l : ℂ) • a) ((k : ℂ) • b) E φ (start s L i) (size s L i) (start s' M j) (size s' M j) (angle (size s L i) p) (angle (size s' M j) q) (ψ i j p q)) ∧
      ∀ (I J : ℕ) (t : ℝ), 0 ≤ t →
        ∑ i ∈ Finset.range I, ∑ j ∈ Finset.range J, ∑ p ∈ Finset.range (size s L i), ∑ q ∈ Finset.range (size s' M j),
          ‖turn (-E * t) • shown (start s L i) (size s L i) (start s' M j) (size s' M j) φ (angle (size s L i) p + f * t) (angle (size s' M j) q + g * t) - ψ i j p q t‖ ^ 2 ≤ (t * (8 * √(‖a‖ ^ 2 * ((G + l) * l) + ‖b‖ ^ 2 * ((H + k) * k)))) ^ 2 ∧
        ∑ i ∈ Finset.range I, ∑ j ∈ Finset.range J, ∑ p ∈ Finset.range (size s L i), ∑ q ∈ Finset.range (size s' M j),
          |‖shown (start s L i) (size s L i) (start s' M j) (size s' M j) φ (angle (size s L i) p + f * t) (angle (size s' M j) q + g * t)‖ ^ 2 - ‖shown (start s L i) (size s L i) (start s' M j) (size s' M j) φ (angle (size s L i) p) (angle (size s' M j) q)‖ ^ 2| ≤ 2 * (t * (8 * √(‖a‖ ^ 2 * ((G + l) * l) + ‖b‖ ^ 2 * ((H + k) * k)))) := by
  obtain ⟨L, L2, many, small⟩ := small_error l0 G0 strongA a
  obtain ⟨M, M2, many', small'⟩ := small_error k0 H0 strongB b
  obtain ⟨s, s', s0, sL, s0', sM, ψ, story, near⟩ := common_time law st meanA meanB (by omega : 0 < L) (by omega : 0 < M)
  refine ⟨L, M, s, s', many, many', s0, sL, s0', sM, ψ, story, fun I J t t0 => ?_⟩
  set X : ℝ := ‖a‖ ^ 2 * ((G + l) * l) + ‖b‖ ^ 2 * ((H + k) * k) with hX
  have X0 : 0 ≤ X := by positivity
  have e : (t * (8 * √X)) ^ 2 = t ^ 2 * (64 * X) := by rw [mul_pow, mul_pow, Real.sq_sqrt X0]; norm_num
  have first := (near I J t t0).trans (mul_le_mul_of_nonneg_left (by linarith : 16 * (‖(l : ℂ) • a‖ ^ 2 * (L + 2 * TA / L) + ‖(k : ℂ) • b‖ ^ 2 * (M + 2 * TB / M)) ≤ 64 * X) (sq_nonneg t))
  rw [← e] at first
  exact ⟨first, agree st.one s L s' M I J (fun i j p q => (story i j p q).begins) (fun i j p q => (story i j p q).keeps) (by positivity) first⟩

/-- **One hand alone comes back after one round.** With one wave each story repeats after the round of this wave, up to its phase and a small error. So one wave shows a time within its round only. With two waves the hands come back together only after a time in which both have made full rounds. -/
theorem comes_back {f E : ℝ} (f0 : 0 < f) {R : ℝ → W ≃ₗᵢ[ℂ] W} (law : Goes R) {A : W →L[ℂ] W} {φ : ℕ → W} (st : Rests f R A E φ) (c L : ℕ) :
    ∃ ψ : ℝ → W, ψ 0 = view c L φ 0 ∧ Runs f R A c ψ ∧ ‖turn (-E * (2 * Real.pi / f)) • ψ 0 - ψ (2 * Real.pi / f)‖ ≤ ∫ s in (0 : ℝ)..2 * Real.pi / f, ‖rest c L A φ (f * s)‖ := by
  obtain ⟨ψ, h0, _, run, near⟩ := one_history law st c L
  refine ⟨ψ, h0, run, ?_⟩
  have k := near (2 * Real.pi / f) (by positivity)
  have e : view c L φ (f * (2 * Real.pi / f)) = view c L φ 0 := by
    rw [mul_div_cancel₀ _ f0.ne']
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Wavedial.turn_round, mul_zero, turn_zero]
  rw [e, ← h0] at k
  exact k

#print axioms exclusive_hands
#print axioms shown_hands
#print axioms shown_whole
#print axioms shown_most
#print axioms gather
#print axioms place_history
#print axioms common_time
#print axioms agree
#print axioms two_clocks
#print axioms comes_back
end Clocksagree
