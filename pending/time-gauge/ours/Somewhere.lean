import Unfolds

/- **Clocks when every place can be moved on by itself.** In general relativity there is not one law that moves the whole on, but one for every choice of how far each place goes on. None of them changes the state of the universe: this is what the constraints say. `W N` is the movement in which the place `x` goes on by `N x`. This page shows what this means for clocks. Clocks that belong to different places can never agree. Clocks that are read at one place can, and then this place has a history. It does not matter how far the other places are moved on. -/
namespace Somewhere
open scoped InnerProductSpace ComplexConjugate
open Overall Histories OneTime Accord Instants Within Unfolds ContinuousLinearMap

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {ι S : Type*}

/-- A hand that is read at the place `x`. If this place goes on by `N x`, the hand turns by `ω N x`. How far the other places go on makes no difference to it. -/
def Here (W : (S → ℝ) → V ≃ₗᵢ[ℂ] V) (ω : ℝ) (x : S) (b : V →L[ℂ] V) : Prop := ∀ (N : S → ℝ) (v : V), b (W N v) = turn (ω * N x) • W N (b v)

/-- The state obeys every constraint: no place can be moved on in a way that changes it. -/
def Obeys (W : (S → ℝ) → V ≃ₗᵢ[ℂ] V) (Φ : V) : Prop := ∀ N, ∃ p : ℂ, W N Φ = p • Φ

variable {W : (S → ℝ) → V ≃ₗᵢ[ℂ] V} {Φ : V} {ω : ℝ} {x y : S} {b c : V →L[ℂ] V}

/-- **Clocks at different places know nothing of each other.** If the state obeys every constraint, two hands that are read at two different places are at right angles: their agreement is zero. -/
theorem strangers (one : ‖Φ‖ = 1) (obeys : Obeys W Φ) (runs : ω ≠ 0) (hb : Here W ω x b) (hc : Here W ω y c) (xy : x ≠ y) : ⟪b Φ, c Φ⟫_ℂ = 0 := by
  classical
  set N : S → ℝ := fun s => if s = x then Real.pi / ω else 0 with hN
  obtain ⟨p, hp⟩ := obeys N
  have p1 : ‖p‖ = 1 := by
    have := (W N).norm_map Φ
    rwa [hp, norm_smul, one, mul_one] at this
  have pp : conj p * p = 1 := by rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, p1]; simp
  have h1 := hb N Φ
  have h2 := hc N Φ
  have n1 : N x = Real.pi / ω := by simp [hN]
  have n2 : N y = 0 := by simp [hN, xy.symm]
  rw [hp, map_smul, n1, mul_div_cancel₀ _ runs, turn, Complex.exp_pi_mul_I] at h1
  rw [hp, map_smul, n2, mul_zero, turn, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul] at h2
  have e : ⟪p • b Φ, p • c Φ⟫_ℂ = ⟪(-1 : ℂ) • W N (b Φ), W N (c Φ)⟫_ℂ := by rw [h1, h2]
  rw [inner_smul_left, inner_smul_right, ← mul_assoc, pp, one_mul, inner_smul_left, LinearIsometryEquiv.inner_map_map] at e
  simp only [map_neg, map_one] at e
  linear_combination e / 2

/-- **Clocks at different places can never agree.** However good they are, what the two hands do to the state differs by at least `√(2 (1 - ε²))`. For clocks that agree the difference is near zero. So whoever compares two distant clocks has to read both at one place, by signals for example. -/
theorem never (one : ‖Φ‖ = 1) (obeys : Obeys W Φ) (runs : ω ≠ 0) (hb : Here W ω x b) (hc : Here W ω y c) (xy : x ≠ y) {ε : ℝ} (cb : 1 - ε ^ 2 ≤ ‖b Φ‖ ^ 2) (cc : 1 - ε ^ 2 ≤ ‖c Φ‖ ^ 2) : 2 * (1 - ε ^ 2) ≤ ‖b Φ - c Φ‖ ^ 2 := by
  rw [norm_sub_sq (𝕜 := ℂ), strangers one obeys runs hb hc xy, map_zero]
  linarith

section here
variable [Fintype ι] {b : ι → V →L[ℂ] V} {K : ℕ} {δ ε : ℝ}

omit [Fintype ι] in
/-- **Every place has a time of its own.** Let clocks be read at the place `x`, and let them agree there. Then for every way to move the places on in which `x` goes on evenly, all conditions of `Unfolds.Crowd` hold. So everything on that page holds for this place: a history with a law comes out of the state. -/
theorem here (h : Agree b Φ K δ ε) (obeys : Obeys W Φ) (runs : ω ≠ 0) (read : ∀ i, Here W ω x (b i)) {N : S → ℝ} (even : N x = 1) : Crowd (fun t => W fun s => t * N s) b Φ K ω δ ε where
  toAgree := h
  rest t := obeys _
  ticks t i v := by
    have := read i (fun s => t * N s) v
    rwa [even, mul_one] at this
  runs := runs

/-- **It does not matter how the other places are moved on.** Every movement in which `x` goes on by the same amount takes the history at `x` to the same state. So the history at a place depends on the state and on the clocks that are read there, and not on how space is cut out of spacetime elsewhere. -/
theorem slices (h : Agree b Φ K δ ε) (obeys : Obeys W Φ) (read : ∀ i, Here W ω x (b i)) (N : S → ℝ) : ∃ p : ℂ, ‖p‖ = 1 ∧ ∀ t, W N (told b Φ K ω t) = p • told b Φ K ω (t + N x) := by
  obtain ⟨p, hp⟩ := obeys N
  have p1 : ‖p‖ = 1 := by
    have := (W N).norm_map Φ
    rwa [hp, norm_smul, h.one, mul_one] at this
  refine ⟨p, p1, fun t => ?_⟩
  have mt : ∀ v, mean b (W N v) = turn (ω * N x) • W N (mean b v) := fun v => by
    simp only [mean_apply, read _ N v, map_smul, map_sum, ← Finset.smul_sum]
    rw [smul_comm]
  have uu : conj (turn (ω * N x)) * turn (ω * N x) = 1 := by rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, turn_norm]; simp
  have pw : ∀ l : ℕ, W N ((mean b ^ l) Φ) = conj (turn (ω * N x)) ^ l • (mean b ^ l) (W N Φ) := fun l => by
    induction l with
    | zero => simp
    | succ l ih =>
      have e : ∀ w, (mean b ^ (l + 1)) w = mean b ((mean b ^ l) w) := fun w => by rw [pow_succ']; rfl
      have k := mt ((mean b ^ l) Φ)
      rw [ih, map_smul] at k
      rw [e, e, pow_succ', mul_smul, k, smul_smul, uu, one_smul]
  have m : ∀ z : ℂ, W N (ask (mean b) K z Φ) = p • ask (mean b) K (z * turn (ω * N x)) Φ := fun z => by
    rw [← map_smul, ← hp]
    simp only [ask, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply, map_smul, map_sum, pw]
    refine congrArg _ (Finset.sum_congr rfl fun l _ => ?_)
    rw [smul_smul, map_mul, mul_pow]
  rw [told, told, map_smul, m, ← Anyhow.turn_split, smul_comm]

end here

section example_
variable {G : Type*} [AddCommGroup G]

/-- A sharp peak in any angle that really turns has the length one. -/
theorem peak_norm {r : G → ℂ} (h : Peaked.Reading r) {L : ℕ} (hL : L ≠ 0) : ‖as fun g => Peaked.kernel L (r g)‖ = 1 := by
  have r0 : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero hL
  have hp : ∀ l : ℕ, Held fun g => r g ^ l := fun l => ⟨1, fun g => by rw [norm_pow, h.size, one_pow]⟩
  have hs : Held fun g => ∑ l ∈ Finset.range L, r g ^ l := by
    refine ⟨L, fun g => (norm_sum_le_of_le _ fun l _ => (?_ : _ ≤ (1 : ℝ))).trans_eq (by simp)⟩
    rw [norm_pow, h.size, one_pow]
  have e : (as fun g => Peaked.kernel L (r g)) = (((√L)⁻¹ : ℝ) : ℂ) • ∑ l ∈ Finset.range L, as fun g => r g ^ l := by
    rw [← as_sum _ hp, ← as_smul _ hs]
    rfl
  have o : ∀ l < L, ∀ k < L, l ≠ k → ⟪as (fun g => r g ^ l), as (fun g => r g ^ k)⟫_ℂ = 0 := by
    have up : ∀ l k : ℕ, l < k → ⟪as (fun g => r g ^ l), as (fun g => r g ^ k)⟫_ℂ = 0 := fun l k lk => by
      rw [as_inner (hp l) (hp k), ← show overall (fun g => r g ^ (k - l)) = 0 by rw [h.power, if_neg (by omega)]]
      refine congrArg overall (funext fun g => ?_)
      have k1 : conj (r g ^ l) * r g ^ l = 1 := by rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow, h.size]; simp
      have k2 : r g ^ k = r g ^ l * r g ^ (k - l) := by rw [← pow_add]; congr 1; omega
      rw [RCLike.inner_apply, k2]
      linear_combination r g ^ (k - l) * k1
    intro l _ k _ lk
    rcases Nat.lt_or_gt_of_ne lk with a | a
    · exact up l k a
    · rw [← inner_conj_symm, up k l a, map_zero]
  have n1 : ∀ l : ℕ, ‖as (fun g => r g ^ l)‖ = 1 := fun l => as_norm fun g => by rw [norm_pow, h.size, one_pow]
  have sq : ‖as fun g => Peaked.kernel L (r g)‖ ^ 2 = 1 := by
    rw [e, norm_smul, mul_pow, Partless.sum_sq L o, Complex.norm_real, norm_inv, inv_pow, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt r0.le]
    simp only [n1, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    exact inv_mul_cancel₀ r0.ne'
  nlinarith [norm_nonneg (as fun g => Peaked.kernel L (r g)), sq_nonneg (‖as fun g => Peaked.kernel L (r g)‖ - 1)]

/-- Two clocks at every place. The first at the place `x` stands at the angle `g.1 x`, the second is ahead of it by `g.2`. -/
noncomputable def angle (x : S) (i : Bool) (g : (S → ℝ) × ℝ) : ℂ := turn (if i then g.1 x + g.2 else g.1 x)

theorem angle_norm (x : S) (i : Bool) (g : (S → ℝ) × ℝ) : ‖angle x i g‖ = 1 := turn_norm _

theorem angle_add (x : S) (i : Bool) (g s : (S → ℝ) × ℝ) : angle x i (g + s) = angle x i g * angle x i s := by
  cases i
  · simp only [angle, Prod.fst_add, Pi.add_apply, Bool.false_eq_true, if_false]
    rw [turn_add, mul_comm]
  · simp only [angle, Prod.fst_add, Prod.snd_add, Pi.add_apply, if_true]
    rw [mul_comm, ← turn_add]
    congr 1
    ring

theorem ahead : Peaked.Reading fun g : (S → ℝ) × ℝ => turn g.2 where
  size g := turn_norm _
  turns l hl := by
    have l0 : (l : ℝ) ≠ 0 := by exact_mod_cast hl
    have pw : ∀ (n : ℕ) (x : ℝ), turn x ^ n = turn (n * x) := fun n x => by
      rw [turn, turn, ← Complex.exp_nat_mul]
      push_cast
      ring_nf
    refine ⟨(0, Real.pi / l), -1, by norm_num, fun g => ?_⟩
    rw [Prod.snd_add, turn_add, mul_pow, pw l (Real.pi / l), mul_div_cancel₀ _ l0, turn, Complex.exp_pi_mul_I]

/-- The two clocks at a place are nearly together. Nothing else is fixed. -/
noncomputable def places (S : Type*) (L : ℕ) : World ((S → ℝ) × ℝ) ℂ := as fun g => Peaked.kernel L (turn g.2)

/-- **There is such a universe.** For any set of places `S` there is a state that obeys every constraint, with two clocks at every place that agree as well as one likes, for any number of moments. If `L` is large enough for this number, every place has a history (`here`), and clocks at different places do not agree (`never`). -/
theorem possible {L : ℕ} (hL : L ≠ 0) (K : ℕ) :
    Obeys (fun N : S → ℝ => Anyhow.go (Nochoice.idle ((S → ℝ) × ℝ) ℂ) (N, 0)) (places S L) ∧
    ∀ x : S, Agree (fun i : Bool => Nochoice.spun (angle x i) (1 : ℂ →L[ℂ] ℂ)) (places S L) K (2 / √L) 0 ∧
      ∀ i : Bool, Here (fun N : S → ℝ => Anyhow.go (Nochoice.idle ((S → ℝ) × ℝ) ℂ) (N, 0)) 1 x (Nochoice.spun (angle x i) (1 : ℂ →L[ℂ] ℂ)) := by
  have hh : Held fun g : (S → ℝ) × ℝ => Peaked.kernel L (turn g.2) := ⟨_, fun g => Peaked.kernel_le L (turn_norm _)⟩
  have h1 : ∀ (x : S) (i : Bool) {f : (S → ℝ) × ℝ → ℂ}, Held f → Held fun g => angle x i g • (1 : ℂ →L[ℂ] ℂ) (f g) := fun x i f hf => by
    obtain ⟨C, hC⟩ := hf
    exact ⟨C, fun g => by rw [norm_smul, angle_norm, one_mul, ContinuousLinearMap.one_apply]; exact hC g⟩
  refine ⟨fun N => ⟨1, ?_⟩, fun x => ⟨⟨peak_norm ahead hL, fun i => ?_, fun i j => ?_, fun i j => ?_, fun i => ?_, le_rfl⟩, fun i N v => ?_⟩⟩
  · rw [one_smul, places, Anyhow.go_as _ _ hh]
    refine congrArg as (funext fun g => ?_)
    simp only [Prod.snd_sub, sub_zero]
    rfl
  · exact (Nochoice.spun_small (angle_norm x i) _).trans (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp)
  · refine agree fun f hf => ?_
    simp only [ContinuousLinearMap.mul_apply]
    rw [Nochoice.spun_as (angle_norm x j) _ hf, Nochoice.spun_as (angle_norm x i) _ (h1 x j hf), Nochoice.spun_as (angle_norm x i) _ hf, Nochoice.spun_as (angle_norm x j) _ (h1 x i hf)]
    refine congrArg as (funext fun g => ?_)
    simp only [ContinuousLinearMap.one_apply]
    rw [smul_comm]
  · have bound : ∀ g : (S → ℝ) × ℝ, ‖angle x true g - angle x false g‖ = ‖turn g.2 - 1‖ := fun g => by
      have : angle x true g = turn g.2 * angle x false g := by
        simp only [angle, if_true, Bool.false_eq_true, if_false]
        rw [turn_add]
      rw [this, show turn g.2 * angle x false g - angle x false g = (turn g.2 - 1) * angle x false g by ring, norm_mul, angle_norm, mul_one]
    have both : ∀ g : (S → ℝ) × ℝ, ‖angle x i g - angle x j g‖ ≤ ‖turn g.2 - 1‖ := fun g => by
      cases i <;> cases j
      · simp
      · rw [norm_sub_rev, bound]
      · rw [bound]
      · simp
    have e : Nochoice.spun (angle x i) (1 : ℂ →L[ℂ] ℂ) (places S L) - Nochoice.spun (angle x j) (1 : ℂ →L[ℂ] ℂ) (places S L) = as fun g => (angle x i g - angle x j g) • Peaked.kernel L (turn g.2) := by
      rw [places, Nochoice.spun_as (angle_norm x i) _ hh, Nochoice.spun_as (angle_norm x j) _ hh, sub_eq_add_neg, ← neg_one_smul ℂ (as _), ← as_smul _ (h1 x j hh), ← as_add (h1 x i hh) (show Held fun g => (-1 : ℂ) • angle x j g • (1 : ℂ →L[ℂ] ℂ) (Peaked.kernel L (turn g.2)) from (h1 x j hh).smul (-1))]
      refine congrArg as (funext fun g => ?_)
      simp only [ContinuousLinearMap.one_apply, smul_eq_mul]
      ring
    rw [e]
    refine Ourtime.as_le (by positivity) fun g => ?_
    rw [norm_smul, mul_comm]
    exact (mul_le_mul_of_nonneg_left (both g) (norm_nonneg _)).trans (Peaked.kernel_far L (turn_norm _))
  · have p : ∀ l : ℕ, (Nochoice.spun (angle x i) (1 : ℂ →L[ℂ] ℂ) ^ l) (places S L) = as fun g => angle x i g ^ l * Peaked.kernel L (turn g.2) := fun l => by
      induction l with
      | zero => simp [places]
      | succ l ih =>
        have hl : Held fun g : (S → ℝ) × ℝ => angle x i g ^ l * Peaked.kernel L (turn g.2) := by
          obtain ⟨C, hC⟩ := hh
          exact ⟨C, fun g => by rw [norm_mul, norm_pow, angle_norm, one_pow, one_mul]; exact hC g⟩
        rw [pow_succ', ContinuousLinearMap.mul_apply, ih, Nochoice.spun_as (angle_norm x i) _ hl]
        refine congrArg as (funext fun g => ?_)
        rw [ContinuousLinearMap.one_apply, smul_eq_mul, pow_succ', mul_assoc]
    have hl : Held fun g : (S → ℝ) × ℝ => angle x i g ^ (K - 1) * Peaked.kernel L (turn g.2) := by
      obtain ⟨C, hC⟩ := hh
      exact ⟨C, fun g => by rw [norm_mul, norm_pow, angle_norm, one_pow, one_mul]; exact hC g⟩
    have one := peak_norm (ahead (S := S)) hL
    have n : ‖as fun g : (S → ℝ) × ℝ => angle x i g ^ (K - 1) * Peaked.kernel L (turn g.2)‖ ^ 2 = 1 := by
      refine Eq.trans ?_ (show ‖as fun g : (S → ℝ) × ℝ => Peaked.kernel L (turn g.2)‖ ^ 2 = 1 by rw [one, one_pow])
      rw [as_sq hl, as_sq hh]
      refine congrArg (fun f => (overall f).re) (funext fun g => ?_)
      have k : conj (angle x i g ^ (K - 1)) * angle x i g ^ (K - 1) = 1 := by rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow, angle_norm]; simp
      rw [RCLike.inner_apply, RCLike.inner_apply, map_mul]
      linear_combination (Peaked.kernel L (turn g.2) * conj (Peaked.kernel L (turn g.2))) * k
    rw [p, n]
    norm_num
  · have := Nochoice.spun_turns (angle_norm x i) (angle_add x i) (1 : ℂ →L[ℂ] ℂ) (N, 0) v
    beta_reduce
    rw [this, one_mul]
    congr 1
    cases i <;> simp [angle]

end example_

#print axioms strangers
#print axioms never
#print axioms here
#print axioms slices
#print axioms peak_norm
#print axioms angle_norm
#print axioms angle_add
#print axioms ahead
#print axioms possible
end Somewhere
