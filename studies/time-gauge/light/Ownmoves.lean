import Ownstate

/- **How far a state strays from the law of a classical wave.** A state of light and matter in which the hand and the strength of each wave are nearly numbers at the time zero follows the law of the matter in the classical wave with these numbers, and the error at every later time is bounded by the errors at the time zero (`strays`). The reason is that the law without the interaction only turns the hands and leaves the strengths alone. This is used in `Owndivide` for the parts of a history. -/
namespace Ownmoves
open scoped InnerProductSpace ComplexConjugate
open Overall OneTime Within Unfolds Matched Allwaves Inlight ContinuousLinearMap
open Histories hiding push
open Accord hiding only
open Stored Waveclocks Overtones Travels Anyroom MeasureTheory
open Atomlight Truecounts Strength Truelight

section hands
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

/-- **The reversed hand of a wave points nearly at the mirrored number, if the hand points nearly at the number.** The hand `a` loses nothing when it is applied after its reverse. If `a x` is `w x` up to `d`, the square of the error of the reversed hand is at most `d ^ 2 + 2 d ‖x‖`. -/
theorem back_sq {a : V →L[ℂ] V} (full : a * adjoint a = 1) (small : ‖a‖ ≤ 1) (x : V) {w : ℂ} (hw : ‖w‖ = 1) : ‖adjoint a x - conj w • x‖ ^ 2 ≤ ‖a x - w • x‖ ^ 2 + 2 * (‖a x - w • x‖ * ‖x‖) := by
  have iso : adjoint (adjoint a) * adjoint a = 1 := by rw [adjoint_adjoint]; exact full
  have l1 : ‖adjoint a x‖ = ‖x‖ := same_len iso x
  have l2 : ‖conj w • x‖ = ‖x‖ := by rw [norm_smul, RCLike.norm_conj, hw, one_mul]
  have l3 : ‖w • x‖ = ‖x‖ := by rw [norm_smul, hw, one_mul]
  have l4 : ‖a x‖ ≤ ‖x‖ := Anyclocks.below small x
  have r : RCLike.re ⟪adjoint a x, conj w • x⟫_ℂ = RCLike.re ⟪a x, w • x⟫_ℂ := by
    have e : ⟪adjoint a x, conj w • x⟫_ℂ = conj ⟪a x, w • x⟫_ℂ := by
      rw [inner_smul_right, inner_smul_right, adjoint_inner_left, map_mul, inner_conj_symm]
    rw [e]
    exact Complex.conj_re _
  have e1 := norm_sub_sq (𝕜 := ℂ) (adjoint a x) (conj w • x)
  have e2 := norm_sub_sq (𝕜 := ℂ) (a x) (w • x)
  rw [l1, l2, r] at e1
  rw [l3] at e2
  have d : ‖x‖ - ‖a x‖ ≤ ‖a x - w • x‖ := by
    have := norm_sub_norm_le (w • x) (a x)
    rwa [l3, norm_sub_rev] at this
  nlinarith [norm_nonneg (a x), norm_nonneg x, norm_nonneg (a x - w • x), mul_le_mul_of_nonneg_right d (add_nonneg (norm_nonneg x) (norm_nonneg (a x)))]

/-- The same in the mean square over several states whose chances add up to one. -/
theorem back_sum {a : V →L[ℂ] V} (full : a * adjoint a = 1) (small : ‖a‖ ≤ 1) {J : Type*} [Fintype J] (x : J → V) (one : ∑ j, ‖x j‖ ^ 2 = 1) {w : J → ℂ} (hw : ∀ j, ‖w j‖ = 1) {δ : ℝ} (d0 : 0 ≤ δ) (h : ∑ j, ‖a (x j) - w j • x j‖ ^ 2 ≤ δ ^ 2) :
    ∑ j, ‖adjoint a (x j) - conj (w j) • x j‖ ^ 2 ≤ δ ^ 2 + 2 * δ := by
  refine (Finset.sum_le_sum fun j _ => back_sq full small (x j) (hw j)).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have c := cs d0 zero_le_one h (by rw [one_pow, one])
  linarith

end hands

section field
variable {κ : Type*} [Countable κ] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] {f : κ → ℝ} {R : ℝ → W ≃ₗᵢ[ℂ] W}

/-- What is done to the rest does not disturb the hand of a wave. -/
theorem hand_beside (B : W →L[ℂ] W) (k : κ) (y : Field κ W) : hand k (beside B y) = beside B (hand k y) := by
  have e : beside (κ := κ) B * hand k = hand k * beside B := (beside_swap B 0 (Finsupp.single k 1)).eq
  exact (congrArg (fun A : Field κ W →L[ℂ] Field κ W => A y) e).symm

/-- It does not disturb the reversed hand either. -/
theorem put_beside (B : W →L[ℂ] W) (k : κ) (y : Field κ W) : adjoint (hand (W := W) k) (beside B y) = beside B (adjoint (hand (W := W) k) y) := by
  have e : beside (κ := κ) B * adjoint (hand (W := W) k) = adjoint (hand (W := W) k) * beside B := by rw [hand_take]; exact (beside_put _ _).eq
  exact (congrArg (fun A : Field κ W →L[ℂ] Field κ W => A y) e).symm

omit [CompleteSpace W] in
/-- And it does not disturb the strength of a wave. -/
theorem dim_beside (B : W →L[ℂ] W) (k : κ) (M : ℕ) (y : Field κ W) : dim k M (beside B y) = beside B (dim k M y) := by
  have e : dim (W := W) k M * beside (κ := κ) B = beside B * dim k M := weigh_beside B
  exact congrArg (fun A : Field κ W →L[ℂ] Field κ W => A y) e

/-- **A law without the interaction only turns the hand of a wave.** So the error of the hand in a state is the same before and after such a law. -/
theorem hand_after (m : ℝ → W ≃ₗᵢ[ℂ] W) (k : κ) (t : ℝ) (y : Field κ W) (w : ℂ) : ‖hand k (law f m t y) - (w * turn (-f k * t)) • law f m t y‖ = ‖hand k y - w • y‖ := by
  have e : hand k (law f m t y) - (w * turn (-f k * t)) • law f m t y = turn (-f k * t) • law f m t (hand k y - w • y) := by
    rw [Onlywaves.hand_ticks, map_sub, map_smul, smul_sub, smul_smul, mul_comm w]
  rw [e, norm_smul, turn_norm, one_mul, LinearIsometryEquiv.norm_map]

/-- The same for the reversed hand. -/
theorem put_after (m : ℝ → W ≃ₗᵢ[ℂ] W) (k : κ) (t : ℝ) (y : Field κ W) (w : ℂ) : ‖adjoint (hand (W := W) k) (law f m t y) - conj (w * turn (-f k * t)) • law f m t y‖ = ‖adjoint (hand (W := W) k) y - conj w • y‖ := by
  have e : adjoint (hand (W := W) k) (law f m t y) - conj (w * turn (-f k * t)) • law f m t y = conj (turn (-f k * t)) • law f m t (adjoint (hand (W := W) k) y - conj w • y) := by
    rw [turned_star (turn_norm _) (Onlywaves.hand_ticks m k t), map_sub, map_smul, smul_sub, smul_smul, map_mul, mul_comm (conj w)]
  rw [e, norm_smul, RCLike.norm_conj, turn_norm, one_mul, LinearIsometryEquiv.norm_map]

omit [CompleteSpace W] in
/-- A law without the interaction leaves the strength of a wave alone. -/
theorem dim_after (m : ℝ → W ≃ₗᵢ[ℂ] W) (k : κ) (M : ℕ) (t : ℝ) (y : Field κ W) (c : ℂ) : ‖dim k M (law f m t y) - c • law f m t y‖ = ‖dim k M y - c • y‖ := by
  have e : dim k M (law f m t y) = law f m t (dim k M y) := weigh_law t y
  rw [e, ← map_smul, ← map_sub, LinearIsometryEquiv.norm_map]

omit [CompleteSpace W] in
/-- If the law `m t` of the rest turns the quantity `B` into `B'`, the law with the light beside it does the same. -/
theorem law_beside {m : ℝ → W ≃ₗᵢ[ℂ] W} {t : ℝ} {B B' : W →L[ℂ] W} (h : ∀ z, B (m t z) = m t (B' z)) (x : Field κ W) : beside B (law f m t x) = law f m t (beside B' x) :=
  same fun n => by rw [beside_at, law_at, law_at, beside_at, map_smul, h]

/-- The errors of the hand, of the reversed hand and of the strength of the waves in the state `y`, weighted with what the matter does. -/
noncomputable def miss (g : κ → W →L[ℂ] W) (N : κ → ℕ) (s : Finset κ) (ρ : κ → ℝ) (w : κ → ℂ) (y : Field κ W) : ℝ :=
  ∑ k ∈ s, ‖beside (κ := κ) (g k)‖ * (2 * ‖dim k (N k) y - (ρ k : ℂ) • y‖ + (‖hand k y - w k • y‖ + ‖adjoint (hand (W := W) k) y - conj (w k) • y‖))

theorem miss_pos (g : κ → W →L[ℂ] W) (N : κ → ℕ) (s : Finset κ) (ρ : κ → ℝ) (w : κ → ℂ) (y : Field κ W) : 0 ≤ miss g N s ρ w y :=
  Finset.sum_nonneg fun _ _ => by positivity

/-- **A state strays from the law of the classical wave by at most the time times the errors at the time zero.** `U` is the law of light and matter together, and `m` is the law of everything except the light in the classical wave with the amplitudes `ρ k * w k`. -/
theorem strays {U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W} (g : κ → W →L[ℂ] W) (N : κ → ℕ) (s : Finset κ) (hU : Evolves (law f R) U fun _ => glow g N s) {m : ℝ → W ≃ₗᵢ[ℂ] W} {ρ : κ → ℝ} (ρ1 : ∀ k, |ρ k| ≤ 1) {w : κ → ℂ} (w1 : ∀ k, ‖w k‖ = 1)
    (hm : Evolves R m (drive g (fun k => -f k) s fun k => ρ k * w k)) (y : Field κ W) {t : ℝ} (t0 : 0 ≤ t) : ‖U t y - law f m t y‖ ≤ t * miss g N s ρ w y := by
  have hS := true_strong (f := f) (R := R) g N s (η := ∑ k ∈ s, √(1 / (N k : ℝ))) (fun k hk => Finset.single_le_sum (f := fun k => √(1 / (N k : ℝ))) (fun _ _ => Real.sqrt_nonneg _) hk) hU
  have hM : Evolves (law f R) (law f m) (drive (fun k => beside (κ := κ) (g k)) (fun k => -f k) s fun k => ρ k * w k) := by
    have := carry (f := f) hm (fun t => drive_le g _ s (fun k => by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, w1, mul_one]; exact ρ1 k) t) fun t => by rw [beside_star, hm.sym]
    simpa only [beside_drive] using this
  have F0 := miss_pos g N s ρ w y
  have d := drifts (J := Unit) (U₀ := law f R) (U := law f m) (H := drive (fun k => beside (κ := κ) (g k)) (fun k => -f k) s fun k => ρ k * w k) (M := fun _ => U) (K := fun _ _ => glow g N s) (C := fun _ => 1) (r := 0) hM (fun _ => hU) (fun _ t x => by simp [turn]) (fun _ => y) F0 t0 fun t' _ _ => by
    rw [Finset.univ_unique, Finset.sum_singleton]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    have fe := hS.felt ρ ρ1 w w1 t' (law f m t' y)
    rw [← glow_pull] at fe
    have e : ((1 : Field κ W →L[ℂ] Field κ W) * drive (fun k => beside (κ := κ) (g k)) (fun k => -f k) s (fun k => ρ k * w k) t' - glow g N s * 1) (law f m t' y) = -((glow g N s - drive (fun k => beside (κ := κ) (g k)) (fun k => -f k) s (fun k => ρ k * w k) t') (law f m t' y)) := by
      rw [one_mul, mul_one, ← ContinuousLinearMap.neg_apply, neg_sub]
    rw [e, norm_neg]
    refine fe.trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_))
    rw [dim_after, hand_after, put_after]
  rw [Finset.univ_unique, Finset.sum_singleton] at d
  have d' := (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg t0 F0) two_ne_zero).mp d
  have z : turn (0 * t) = 1 := by simp [turn]
  rwa [ContinuousLinearMap.one_apply, ContinuousLinearMap.one_apply, z, one_smul, norm_sub_rev] at d'

end field

#print axioms back_sq
#print axioms back_sum
#print axioms hand_beside
#print axioms put_beside
#print axioms dim_beside
#print axioms hand_after
#print axioms put_after
#print axioms dim_after
#print axioms law_beside
#print axioms miss_pos
#print axioms strays
end Ownmoves
