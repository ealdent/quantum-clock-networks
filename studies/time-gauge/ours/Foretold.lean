import Imperfect
import Scatter

/- **Clocks that only have to behave in our own history.** A real clock does not turn evenly in every state that the world could be in: heat it enough and it is no clock at all. So here nothing is asked of the clocks in states that do not occur. The only states used are the state of the whole and the states after the common hand has been read. In these states a later reading has to be the earlier one plus the time that has passed, up to a small error `ε`. This is what we check when we use clocks. -/
namespace Foretold
open scoped InnerProductSpace ComplexConjugate
open Overall Instants OneTime Imperfect ContinuousLinearMap

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
variable {go : ℝ → V →ₗᵢ[ℂ] V} {ω : ℝ} {M : V →L[ℂ] V} {Ψ : V}

theorem smooth_small (hM : ‖M‖ ≤ 1) (v : V) : ‖smooth go ω M hM v‖ ≤ ‖v‖ := by
  set x := smooth go ω M hM v with hx
  have b : ‖⟪x, x⟫_ℂ‖ ≤ 1 * ‖v‖ * ‖x‖ := by
    conv_lhs => rw [hx, smooth, even_inner]
    exact overall_le (entry (seen_le hM) v _)
  rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm, one_mul] at b
  rcases (norm_nonneg x).eq_or_lt with z | z
  · rw [← z]; positivity
  · nlinarith

/-- In a state in which later readings can be foretold up to `r`, the even part of the hand does the same as the hand, up to `r`. -/
theorem smooth_at (zero : ∀ v, go 0 v = v) (add : ∀ s t v, go (s + t) v = go s (go t v)) (hM : ‖M‖ ≤ 1) {v : V} {r : ℝ} (foretold : ∀ t, ‖M (go t v) - turn (ω * t) • go t (M v)‖ ≤ r) : ‖smooth go ω M hM v - M v‖ ≤ r := by
  refine even_near (seen_le hM) M fun s => ?_
  have e : seen go ω M s v - M v = conj (turn (ω * s)) • go (-s) (M (go s v) - turn (ω * s) • go s (M v)) := by
    rw [seen_apply, map_sub, smul_sub, map_smul, smul_smul, conj_turn, one_smul, ← add, neg_add_cancel, zero]
  rw [e, norm_smul, RCLike.norm_conj, turn_norm, one_mul, LinearIsometry.norm_map]
  exact foretold s

omit [CompleteSpace V] in
theorem pow_next (M : V →L[ℂ] V) (l : ℕ) (v : V) : (M ^ (l + 1)) v = M ((M ^ l) v) := by rw [pow_succ']; rfl

omit [CompleteSpace V] in
theorem pow_small (hM : ∀ v, ‖M v‖ ≤ ‖v‖) (l : ℕ) (v : V) : ‖(M ^ l) v‖ ≤ ‖v‖ := by
  induction l with
  | zero => simp
  | succ l ih => rw [pow_next]; exact (hM _).trans ih

/-- After `l` readings the error has added up to at most `l ε`. -/
theorem smooth_pow (zero : ∀ v, go 0 v = v) (add : ∀ s t v, go (s + t) v = go s (go t v)) (hM : ‖M‖ ≤ 1) {ε : ℝ} {n : ℕ} (foretold : ∀ j < n, ∀ t, ‖M (go t ((M ^ j) Ψ)) - turn (ω * t) • go t (M ((M ^ j) Ψ))‖ ≤ ε) {l : ℕ} (hl : l ≤ n) :
    ‖(smooth go ω M hM ^ l) Ψ - (M ^ l) Ψ‖ ≤ l * ε := by
  induction l with
  | zero => simp
  | succ l ih =>
    have a := ih (by omega)
    have b := smooth_at zero add hM (foretold l (by omega))
    have c := smooth_small (go := go) (ω := ω) hM ((smooth go ω M hM ^ l) Ψ - (M ^ l) Ψ)
    rw [pow_next, pow_next, show smooth go ω M hM ((smooth go ω M hM ^ l) Ψ) - M ((M ^ l) Ψ) = smooth go ω M hM ((smooth go ω M hM ^ l) Ψ - (M ^ l) Ψ) + (smooth go ω M hM ((M ^ l) Ψ) - M ((M ^ l) Ψ)) by rw [map_sub]; abel]
    refine (norm_add_le _ _).trans ?_
    push_cast
    linarith

/-- The common hand stays long when it is applied several times. Here `1 - ‖M Ψ‖² ≤ d`. -/
theorem stays (one : ‖Ψ‖ = 1) {κ d : ℝ} (hκ : 0 ≤ κ) (hd : 0 ≤ d) (calm : ∀ v, ‖adjoint M v‖ ^ 2 ≤ ‖M v‖ ^ 2 + κ * ‖v‖ ^ 2) (long : 1 - d ≤ ‖M Ψ‖ ^ 2) {n l : ℕ} (hl : l ≤ n) : 1 - l * (d + n * κ) ≤ ‖(M ^ l) Ψ‖ ^ 2 := by
  induction l with
  | zero => simp [one]
  | succ l ih =>
    have a := ih (by omega)
    have k := keeps one hκ calm l
    set p := ‖(M ^ l) Ψ‖ ^ 2 with hp
    have p0 : 0 ≤ p := by positivity
    have ln : (l : ℝ) * κ ≤ n * κ := by gcongr; omega
    have x0 : 0 ≤ d + n * κ := by positivity
    have step : (1 - (d + n * κ)) * p ≤ ‖(M ^ (l + 1)) Ψ‖ ^ 2 := le_trans (mul_le_mul_of_nonneg_right (by linarith) p0) k
    push_cast
    rcases le_total 0 (1 - (d + n * κ)) with u | u
    · nlinarith [mul_nonneg u (sub_nonneg.mpr a), mul_nonneg (Nat.cast_nonneg (α := ℝ) l) (mul_nonneg x0 x0)]
    · have : (0 : ℝ) ≤ ‖(M ^ (l + 1)) Ψ‖ ^ 2 := by positivity
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) l) x0]

omit [CompleteSpace V] in
/-- The sum of the squares over the marks of the dial. -/
theorem parseval {K : ℕ} (hK : K ≠ 0) (w : ℕ → V) : ∑ k : Fin K, ‖∑ l ∈ Finset.range K, conj (mark K ^ (k : ℕ)) ^ l • w l‖ ^ 2 = K * ∑ l ∈ Finset.range K, ‖w l‖ ^ 2 := by
  have c : ((∑ k : Fin K, ‖∑ l ∈ Finset.range K, conj (mark K ^ (k : ℕ)) ^ l • w l‖ ^ 2 : ℝ) : ℂ) = ((K * ∑ l ∈ Finset.range K, ‖w l‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    have s : ∀ x : V, ((‖x‖ : ℂ)) ^ 2 = ⟪x, x⟫_ℂ := fun x => (inner_self_eq_norm_sq_to_K x).symm
    have e : ∀ (k : Fin K) (l m : ℕ), ⟪conj (mark K ^ (k : ℕ)) ^ l • w l, conj (mark K ^ (k : ℕ)) ^ m • w m⟫_ℂ = (mark K ^ l * conj (mark K ^ m)) ^ (k : ℕ) * ⟪w l, w m⟫_ℂ := fun k l m => by
      rw [inner_smul_left, inner_smul_right]
      simp only [map_pow, Complex.conj_conj]
      ring
    have f : ∀ k : Fin K, ((‖∑ l ∈ Finset.range K, conj (mark K ^ (k : ℕ)) ^ l • w l‖ : ℂ)) ^ 2 = ∑ l ∈ Finset.range K, ∑ m ∈ Finset.range K, (mark K ^ l * conj (mark K ^ m)) ^ (k : ℕ) * ⟪w l, w m⟫_ℂ := fun k => by
      rw [s, sum_inner]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [inner_sum]
      exact Finset.sum_congr rfl fun m _ => e k l m
    rw [Finset.sum_congr rfl fun k _ => f k, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [Finset.sum_comm, Finset.sum_eq_single l]
    · simp only [mark_conj, one_pow, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, s]
    · intro m hm hne
      rw [← Finset.sum_mul, Fin.sum_univ_eq_sum_range (fun k => (mark K ^ l * conj (mark K ^ m)) ^ k), around, zero_mul]
      · intro z
        exact hne ((mark_prim hK).pow_inj (Finset.mem_range.mp hm) (Finset.mem_range.mp hl) (by
          calc mark K ^ m = (mark K ^ l * conj (mark K ^ m)) * mark K ^ m := by rw [z, one_mul]
            _ = mark K ^ l * (mark K ^ m * conj (mark K ^ m)) := by ring
            _ = mark K ^ l := by rw [mark_conj, mul_one]))
      · have p : mark K ^ K = 1 := (mark_prim hK).pow_eq_one
        rw [mul_pow, ← map_pow, ← pow_mul, ← pow_mul, mul_comm _ K, mul_comm _ K, pow_mul, pow_mul, p]
        simp
    · exact fun h => absurd hl h
  exact_mod_cast c

/-- What is asked of the clocks. The common hand `M` has size at most one. Different clocks are different parts of the world, so `M` can nearly be exchanged with its opposite; `κ` is `1 / N` for `N` clocks. The state `Ψ` of the whole does not change, up to a phase. `d` says how much the clocks differ from each other. When the common hand has been read up to `n` times, a later reading can be foretold up to `ε`. -/
structure Reliable (go : ℝ → V →ₗᵢ[ℂ] V) (M : V →L[ℂ] V) (ω : ℝ) (Ψ : V) (κ d ε : ℝ) (n : ℕ) : Prop where
  one : ‖Ψ‖ = 1
  rest : ∀ t, ∃ p : ℂ, go t Ψ = p • Ψ
  zero : ∀ v, go 0 v = v
  add : ∀ s t v, go (s + t) v = go s (go t v)
  runs : ω ≠ 0
  small : ‖M‖ ≤ 1
  calm : ∀ v, ‖adjoint M v‖ ^ 2 ≤ ‖M v‖ ^ 2 + κ * ‖v‖ ^ 2
  agree : 1 - d ≤ ‖M Ψ‖ ^ 2
  foretold : ∀ j < n, ∀ t, ‖M (go t ((M ^ j) Ψ)) - turn (ω * t) • go t (M ((M ^ j) Ψ))‖ ≤ ε

/-- How much is lost in `n` steps. -/
noncomputable def loss (κ d ε : ℝ) (n : ℕ) : ℝ := n * (ε + d + n * κ)

/-- The moment `θ`, made with the even part of the common hand. -/
noncomputable def when (go : ℝ → V →ₗᵢ[ℂ] V) (ω : ℝ) (M : V →L[ℂ] V) (hM : ‖M‖ ≤ 1) (Ψ : V) (K : ℕ) (θ : ℝ) : V := instant (smooth go ω M hM) Ψ K (turn θ)

variable {κ d ε : ℝ} {n : ℕ}

theorem Reliable.ε0 (h : Reliable go M ω Ψ κ d ε n) (hn : n ≠ 0) : 0 ≤ ε := (norm_nonneg _).trans (h.foretold 0 (Nat.pos_of_ne_zero hn) 0)

theorem Reliable.lasts (h : Reliable go M ω Ψ κ d ε n) (hκ : 0 ≤ κ) (hd : 0 ≤ d) (fits : loss κ d ε n < 1) {l : ℕ} (hl : l ≤ n) : 1 - loss κ d ε n ≤ ‖(smooth go ω M h.small ^ l) Ψ‖ := by
  rcases Nat.eq_zero_or_pos n with z | z
  · subst z
    obtain rfl : l = 0 := by omega
    simp [loss, h.one]
  have ε0 := h.ε0 z.ne'
  have a := smooth_pow h.zero h.add h.small h.foretold hl
  have b := stays h.one hκ hd h.calm h.agree hl
  have ln : (l : ℝ) ≤ n := by exact_mod_cast hl
  have x0 : 0 ≤ d + n * κ := by positivity
  have c : 1 - n * (d + n * κ) ≤ ‖(M ^ l) Ψ‖ := by
    have q : ‖(M ^ l) Ψ‖ ≤ 1 := (pow_small (fun v => by simpa using M.le_of_opNorm_le h.small v) l Ψ).trans_eq h.one
    have : ‖(M ^ l) Ψ‖ ^ 2 ≤ ‖(M ^ l) Ψ‖ := by nlinarith [norm_nonneg ((M ^ l) Ψ)]
    have : (l : ℝ) * (d + n * κ) ≤ n * (d + n * κ) := by gcongr
    linarith
  have e : (l : ℝ) * ε ≤ n * ε := by gcongr
  have := norm_sub_norm_le ((M ^ l) Ψ) ((smooth go ω M h.small ^ l) Ψ)
  rw [norm_sub_rev] at this
  rw [loss]
  linarith

/-- **Exact moments from clocks that only behave in our history.** If `K - 1` steps lose less than everything, `(K - 1) (ε + d + (K - 1) κ) < 1`, then the state is exactly an equal sum of `K` moments that can be told apart perfectly, and the movement of the whole takes each moment exactly to the next. -/
theorem Reliable.emerges {K : ℕ} (hK : K ≠ 0) (h : Reliable go M ω Ψ κ d ε (K - 1)) (hκ : 0 ≤ κ) (hd : 0 ≤ d) (fits : loss κ d ε (K - 1) < 1) :
    Orthonormal ℂ (fun k : Fin K => when go ω M h.small Ψ K (2 * Real.pi * (k : ℕ) / K)) ∧ Ψ = (((√K)⁻¹ : ℝ) : ℂ) • ∑ k : Fin K, when go ω M h.small Ψ K (2 * Real.pi * (k : ℕ) / K) ∧
      ∀ t, ∃ p : ℂ, ‖p‖ = 1 ∧ ∀ θ, go t (when go ω M h.small Ψ K θ) = p • when go ω M h.small Ψ K (θ + ω * t) := by
  have T := turning h.one h.rest h.runs (smooth_ticks h.zero h.add h.small)
  have l : ∀ n < K, 0 < ‖(smooth go ω M h.small ^ n) Ψ‖ := fun n hn => lt_of_lt_of_le (by linarith) (h.lasts hκ hd fits (l := n) (by omega))
  have o := apart T hK l
  have w := whole (M := smooth go ω M h.small) h.one hK
  simp only [mark_turn] at o w
  refine ⟨o, w, fun t => ?_⟩
  obtain ⟨p, hp⟩ := h.rest t
  refine ⟨p, ?_, fun θ => ?_⟩
  · have := (go t).norm_map Ψ
    rwa [hp, norm_smul, h.one, mul_one] at this
  · show go t (instant _ Ψ K (turn θ)) = p • instant _ Ψ K (turn (θ + ω * t))
    rw [turn_add]
    exact follows (U := (go t).toContinuousLinearMap) (turn_norm (ω * t)) (fun v => smooth_ticks h.zero h.add h.small t v) hp K (turn θ)

/-- **What goes along with the clocks shows the moments.** Let `X` be anything of size at most one. If in the state after `l` steps it does the same as one more step, up to `η`, then it shows the moments: on average over the `K` moments, the mean square difference between `X` and the angle of the moment is at most `(x + η / (1 - x))² + 4 / K`, where `x = (K - 1) (ε + d + (K - 1) κ)` is the loss. -/
theorem Reliable.along {K : ℕ} (hK : K ≠ 0) (h : Reliable go M ω Ψ κ d ε (K - 1)) (hκ : 0 ≤ κ) (hd : 0 ≤ d) (hε : 0 ≤ ε) (fits : loss κ d ε (K - 1) < 1) {X : V →L[ℂ] V} (hX : ‖X‖ ≤ 1) {η : ℝ}
    (near : ∀ l < K - 1, ‖X ((smooth go ω M h.small ^ l) Ψ) - (smooth go ω M h.small ^ (l + 1)) Ψ‖ ≤ η) :
    (∑ k : Fin K, ‖X (when go ω M h.small Ψ K (2 * Real.pi * (k : ℕ) / K)) - turn (2 * Real.pi * (k : ℕ) / K) • when go ω M h.small Ψ K (2 * Real.pi * (k : ℕ) / K)‖ ^ 2) / K ≤
      (loss κ d ε (K - 1) + η / (1 - loss κ d ε (K - 1))) ^ 2 + 4 / K := by
  set x := loss κ d ε (K - 1) with hx
  set E := smooth go ω M h.small with hE
  have k0 : (0 : ℝ) < K := by exact_mod_cast Nat.pos_of_ne_zero hK
  have x0 : 0 ≤ x := by rw [hx, loss]; positivity
  have y0 : 0 < 1 - x := by linarith
  have last : ∀ l < K, 1 - x ≤ ‖(E ^ l) Ψ‖ := fun l hl => h.lasts hκ hd fits (by omega)
  have most : ∀ l, ‖(E ^ l) Ψ‖ ≤ 1 := fun l => (pow_small (smooth_small h.small) l Ψ).trans_eq h.one
  let w : ℕ → V := fun l => X (rung E Ψ l) - rung E Ψ (if l + 1 = K then 0 else l + 1)
  have rw1 : ∀ l < K, ‖rung E Ψ l‖ = 1 := fun l hl => rung_norm (lt_of_lt_of_le y0 (last l hl))
  have small1 : ∀ l < K, l + 1 ≠ K → ‖w l‖ ≤ x + η / (1 - x) := fun l hl hne => by
    have p1 := lt_of_lt_of_le y0 (last l hl)
    have hl' : l + 1 < K := by omega
    have p2 := lt_of_lt_of_le y0 (last (l + 1) hl')
    set r := ‖(E ^ l) Ψ‖ with hr
    set r' := ‖(E ^ (l + 1)) Ψ‖ with hr'
    have dec : r' ≤ r := by rw [hr', hr, pow_next]; exact smooth_small h.small _
    have e : w l = ((r⁻¹ : ℝ) : ℂ) • (X ((E ^ l) Ψ) - (E ^ (l + 1)) Ψ) + ((r⁻¹ - r'⁻¹ : ℝ) : ℂ) • (E ^ (l + 1)) Ψ := by
      simp only [w, if_neg hne, rung, map_smul]
      rw [← hr, ← hr', smul_sub, Complex.ofReal_sub, sub_smul]
      abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs, ← hr']
    have a1 : r⁻¹ * ‖X ((E ^ l) Ψ) - (E ^ (l + 1)) Ψ‖ ≤ η / (1 - x) := by
      rw [inv_mul_eq_div]
      have := near l (by omega)
      have η0 := (norm_nonneg _).trans this
      gcongr
      exact last l hl
    have a2 : |r⁻¹ - r'⁻¹| * r' ≤ x := by
      have : r⁻¹ ≤ r'⁻¹ := by gcongr
      rw [abs_of_nonpos (by linarith), show -(r⁻¹ - r'⁻¹) * r' = 1 - r' / r by field_simp; ring]
      have : r' ≤ r' / r := by rw [le_div_iff₀ p1]; nlinarith [most l]
      linarith [last (l + 1) hl']
    linarith
  have small2 : ∀ l < K, l + 1 = K → ‖w l‖ ≤ 2 := fun l hl he => by
    simp only [w, if_pos he]
    refine (norm_sub_le _ _).trans ?_
    rw [rw1 0 (Nat.pos_of_ne_zero hK)]
    have : ‖X (rung E Ψ l)‖ ≤ 1 * ‖rung E Ψ l‖ := X.le_of_opNorm_le hX _
    rw [rw1 l hl] at this
    linarith
  have sq : ∑ l ∈ Finset.range K, ‖w l‖ ^ 2 ≤ K * (x + η / (1 - x)) ^ 2 + 4 := by
    have : ∀ l ∈ Finset.range K, ‖w l‖ ^ 2 ≤ (x + η / (1 - x)) ^ 2 + if l = K - 1 then 4 else 0 := fun l hl => by
      have hl := Finset.mem_range.mp hl
      split_ifs with q
      · have := small2 l hl (by omega)
        nlinarith [norm_nonneg (w l), sq_nonneg (x + η / (1 - x))]
      · rw [add_zero]
        have := small1 l hl (by omega)
        gcongr
    refine (Finset.sum_le_sum this).trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_ite_eq' , if_pos (Finset.mem_range.mpr (by omega))]
  have form : ∀ k : Fin K, X (when go ω M h.small Ψ K (2 * Real.pi * (k : ℕ) / K)) - turn (2 * Real.pi * (k : ℕ) / K) • when go ω M h.small Ψ K (2 * Real.pi * (k : ℕ) / K) = (((√K)⁻¹ : ℝ) : ℂ) • ∑ l ∈ Finset.range K, conj (mark K ^ (k : ℕ)) ^ l • w l := fun k => by
    set z := mark K ^ (k : ℕ) with hz
    have zz : z * conj z = 1 := mark_conj K k
    have zK : conj z ^ K = 1 := by rw [hz, ← map_pow, ← pow_mul, mul_comm, pow_mul, (mark_prim hK).pow_eq_one, one_pow, map_one]
    have shift : z • ∑ l ∈ Finset.range K, conj z ^ l • rung E Ψ l = ∑ l ∈ Finset.range K, conj z ^ l • rung E Ψ (if l + 1 = K then 0 else l + 1) := by
      obtain ⟨m, rfl⟩ : ∃ m, K = m + 1 := ⟨K - 1, by omega⟩
      rw [Finset.sum_range_succ', Finset.sum_range_succ, smul_add, Finset.smul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun l hl => ?_
        rw [if_neg (by have := Finset.mem_range.mp hl; omega), smul_smul, pow_succ', ← mul_assoc, zz, one_mul]
      · rw [if_pos rfl, pow_zero, one_smul]
        congr 1
        calc z = z * conj z ^ (m + 1) := by rw [zK, mul_one]
          _ = (z * conj z) * conj z ^ m := by ring
          _ = _ := by rw [zz, one_mul]
    rw [← mark_turn, ← hz]
    show X (instant E Ψ K (turn _)) - z • instant E Ψ K (turn _) = _
    rw [← mark_turn, ← hz, instant, map_smul, smul_comm z, ← smul_sub, shift, map_sum, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_smul, ← smul_sub]
  have tot : ∑ k : Fin K, ‖X (when go ω M h.small Ψ K (2 * Real.pi * (k : ℕ) / K)) - turn (2 * Real.pi * (k : ℕ) / K) • when go ω M h.small Ψ K (2 * Real.pi * (k : ℕ) / K)‖ ^ 2 = ∑ l ∈ Finset.range K, ‖w l‖ ^ 2 := by
    rw [Finset.sum_congr rfl fun k _ => by rw [form k, norm_smul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_pow, Real.sq_sqrt k0.le], ← Finset.mul_sum, parseval hK, inv_mul_cancel_left₀ k0.ne']
  rw [tot, div_le_iff₀ k0]
  refine sq.trans_eq ?_
  field_simp

/-- **The real hand shows the moments.** On average over the `K` moments, the mean square difference between the common hand and the angle of the moment is at most `(x + 2 K ε / (1 - x))² + 4 / K`. -/
theorem Reliable.shows {K : ℕ} (hK : K ≠ 0) (h : Reliable go M ω Ψ κ d ε (K - 1)) (hκ : 0 ≤ κ) (hd : 0 ≤ d) (hε : 0 ≤ ε) (fits : loss κ d ε (K - 1) < 1) :
    (∑ k : Fin K, ‖M (when go ω M h.small Ψ K (2 * Real.pi * (k : ℕ) / K)) - turn (2 * Real.pi * (k : ℕ) / K) • when go ω M h.small Ψ K (2 * Real.pi * (k : ℕ) / K)‖ ^ 2) / K ≤
      (loss κ d ε (K - 1) + 2 * K * ε / (1 - loss κ d ε (K - 1))) ^ 2 + 4 / K := by
  set E := smooth go ω M h.small with hE
  have near : ∀ l < K - 1, ‖M ((E ^ l) Ψ) - (E ^ (l + 1)) Ψ‖ ≤ 2 * K * ε := fun l hl => by
    have a := smooth_pow h.zero h.add h.small h.foretold (show l ≤ K - 1 by omega)
    have b := smooth_pow h.zero h.add h.small h.foretold (show l + 1 ≤ K - 1 by omega)
    have c : ‖M ((E ^ l) Ψ - (M ^ l) Ψ)‖ ≤ l * ε := (by simpa using M.le_of_opNorm_le h.small ((E ^ l) Ψ - (M ^ l) Ψ) : _ ≤ ‖(E ^ l) Ψ - (M ^ l) Ψ‖).trans a
    rw [show M ((E ^ l) Ψ) - (E ^ (l + 1)) Ψ = M ((E ^ l) Ψ - (M ^ l) Ψ) - ((E ^ (l + 1)) Ψ - (M ^ (l + 1)) Ψ) by rw [map_sub, pow_next M l]; abel]
    refine (norm_sub_le _ _).trans ?_
    have : (l : ℝ) + 1 ≤ K := by have : l + 1 ≤ K := by omega
                                 exact_mod_cast this
    push_cast at b
    nlinarith
  exact h.along hK hκ hd hε fits h.small near

/-- **A further thing that agrees with the clocks shows the same time.** Let `X` have size at most one. Suppose that it does what the common hand does in the state of the whole, up to `δ`, and that it is not disturbed by the common hand. Then it shows the moments that the clocks make. `X` can be another clock. It can also be an outside time, if there is one and the clocks follow it. -/
theorem Reliable.joins {K : ℕ} (hK : K ≠ 0) (h : Reliable go M ω Ψ κ d ε (K - 1)) (hκ : 0 ≤ κ) (hd : 0 ≤ d) (hε : 0 ≤ ε) (fits : loss κ d ε (K - 1) < 1) {X : V →L[ℂ] V} (hX : ‖X‖ ≤ 1)
    (free : ∀ v, X (smooth go ω M h.small v) = smooth go ω M h.small (X v)) {δ : ℝ} (hδ : ‖X Ψ - M Ψ‖ ≤ δ) :
    (∑ k : Fin K, ‖X (when go ω M h.small Ψ K (2 * Real.pi * (k : ℕ) / K)) - turn (2 * Real.pi * (k : ℕ) / K) • when go ω M h.small Ψ K (2 * Real.pi * (k : ℕ) / K)‖ ^ 2) / K ≤
      (loss κ d ε (K - 1) + (δ + ε) / (1 - loss κ d ε (K - 1))) ^ 2 + 4 / K := by
  refine h.along hK hκ hd hε fits hX fun l hl => ?_
  set E := smooth go ω M h.small with hE
  have swap : ∀ n : ℕ, X ((E ^ n) Ψ) = (E ^ n) (X Ψ) := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_next, free, ih, ← pow_next]
  have e : (E ^ (l + 1)) Ψ = (E ^ l) (E Ψ) := by rw [pow_succ]; rfl
  rw [swap, e, ← map_sub]
  refine (pow_small (smooth_small h.small) l _).trans ?_
  have a := smooth_at (v := Ψ) h.zero h.add h.small (h.foretold 0 (by omega))
  calc ‖X Ψ - E Ψ‖ = ‖(X Ψ - M Ψ) - (E Ψ - M Ψ)‖ := by congr 1; abel
    _ ≤ _ := (norm_sub_le _ _).trans (add_le_add hδ a)

/-- A thing that nothing in the past and the future of the common hand disturbs is not disturbed by its even part. -/
theorem smooth_free (hM : ‖M‖ ≤ 1) {X : V →L[ℂ] V} (free : ∀ s v, X (go (-s) (M (go s v))) = go (-s) (M (go s (X v)))) (v : V) : X (smooth go ω M hM v) = smooth go ω M hM (X v) := by
  refine ext_inner_right ℂ fun w => ?_
  rw [← adjoint_inner_right, smooth, even_inner, even_inner]
  congr 1
  funext s
  rw [adjoint_inner_right, seen_apply, seen_apply, map_smul, free]

section crowd
variable {ι : Type*} [Fintype ι] {a : ι → V →L[ℂ] V}

omit [CompleteSpace V] in
/-- If the common hand points at `z`, then the single hands do, on average over the clocks. -/
theorem single [Nonempty ι] (small : ∀ i, ‖a i‖ ≤ 1) {Φ : V} (n : ‖Φ‖ = 1) {z : ℂ} (hz : ‖z‖ = 1) : (∑ i, ‖a i Φ - z • Φ‖ ^ 2) / Fintype.card ι ≤ 2 * ‖Accord.mean a Φ - z • Φ‖ := by
  have p : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have e : ∀ i, ‖a i Φ - z • Φ‖ ^ 2 ≤ 2 - 2 * (⟪z • Φ, a i Φ⟫_ℂ).re := fun i => by
    have l : ‖a i Φ‖ ≤ 1 := by simpa [n] using (a i).le_of_opNorm_le (small i) Φ
    have := Scatter.square (a i Φ) (z • Φ)
    rw [norm_smul, hz, n, ← inner_conj_symm, Complex.conj_re] at this
    nlinarith [norm_nonneg (a i Φ)]
  have m : ∑ i, (⟪z • Φ, a i Φ⟫_ℂ).re = Fintype.card ι * (⟪z • Φ, Accord.mean a Φ⟫_ℂ).re := by
    have c : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast p.ne'
    rw [← Complex.re_ofReal_mul, Complex.ofReal_natCast, Accord.mean_apply, inner_smul_right, mul_inv_cancel_left₀ c, inner_sum, Complex.re_sum]
  have u : 1 - ‖Accord.mean a Φ - z • Φ‖ ≤ (⟪z • Φ, Accord.mean a Φ⟫_ℂ).re := by
    have q := (Complex.abs_re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) (z • Φ) (Accord.mean a Φ - z • Φ))
    rw [inner_sub_right, inner_self_eq_norm_sq_to_K, norm_smul, hz, n, one_mul, one_mul] at q
    have := (abs_le.mp q).1
    simp only [Complex.sub_re] at this
    norm_num at this
    linarith
  rw [div_le_iff₀ p]
  calc _ ≤ ∑ i, (2 - 2 * (⟪z • Φ, a i Φ⟫_ℂ).re) := Finset.sum_le_sum fun i _ => e i
    _ = 2 * Fintype.card ι - 2 * (Fintype.card ι * (⟪z • Φ, Accord.mean a Φ⟫_ℂ).re) := by rw [Finset.sum_sub_distrib, ← Finset.mul_sum, m]; simp [mul_comm]
    _ ≤ _ := by nlinarith

/-- **The single clocks show the moments.** On average over all clocks and all `K` moments, the mean square difference between the hand of a clock and the angle of the moment is at most `2 √((x + 2 K ε / (1 - x))² + 4 / K)`. The clocks need not be alike. -/
theorem Reliable.singles [Nonempty ι] (small : ∀ i, ‖a i‖ ≤ 1) {K : ℕ} (hK : K ≠ 0) (h : Reliable go (Accord.mean a) ω Ψ κ d ε (K - 1)) (hκ : 0 ≤ κ) (hd : 0 ≤ d) (hε : 0 ≤ ε) (fits : loss κ d ε (K - 1) < 1) :
    (∑ k : Fin K, (∑ i, ‖a i (when go ω (Accord.mean a) h.small Ψ K (2 * Real.pi * (k : ℕ) / K)) - turn (2 * Real.pi * (k : ℕ) / K) • when go ω (Accord.mean a) h.small Ψ K (2 * Real.pi * (k : ℕ) / K)‖ ^ 2) / Fintype.card ι) / K ≤
      2 * √((loss κ d ε (K - 1) + 2 * K * ε / (1 - loss κ d ε (K - 1))) ^ 2 + 4 / K) := by
  have k0 : (0 : ℝ) < K := by exact_mod_cast Nat.pos_of_ne_zero hK
  have o := (h.emerges hK hκ hd fits).1
  have s := h.shows hK hκ hd hε fits
  set f : Fin K → ℝ := fun k => ‖Accord.mean a (when go ω (Accord.mean a) h.small Ψ K (2 * Real.pi * (k : ℕ) / K)) - turn (2 * Real.pi * (k : ℕ) / K) • when go ω (Accord.mean a) h.small Ψ K (2 * Real.pi * (k : ℕ) / K)‖ with hf
  have c : (∑ k, f k) / K ≤ √((∑ k, f k ^ 2) / K) := by
    refine Real.le_sqrt_of_sq_le ?_
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin K => (1 : ℝ)) f
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at this
    rw [div_pow, div_le_div_iff₀ (by positivity) k0]
    nlinarith
  refine le_trans (div_le_div_of_nonneg_right (Finset.sum_le_sum fun k _ => single small (o.1 k) (turn_norm _)) k0.le) ?_
  rw [← Finset.mul_sum, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (c.trans (Real.sqrt_le_sqrt s)) two_pos.le

end crowd

#print axioms smooth_small
#print axioms smooth_at
#print axioms pow_next
#print axioms pow_small
#print axioms smooth_pow
#print axioms stays
#print axioms parseval
#print axioms Reliable.ε0
#print axioms Reliable.lasts
#print axioms Reliable.emerges
#print axioms Reliable.along
#print axioms Reliable.shows
#print axioms Reliable.joins
#print axioms smooth_free
#print axioms single
#print axioms Reliable.singles
end Foretold
