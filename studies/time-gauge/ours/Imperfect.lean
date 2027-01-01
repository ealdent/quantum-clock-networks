import Overall
import OneTime
import Mathlib.Analysis.InnerProductSpace.Dual

/- **Clocks that are not perfect.** Real hands do not turn quite evenly, and different clocks disturb each other a little. One could fear that the moments of a universe without change then become blurred. They do not. The uneven part of the common hand can be averaged away, and what is left turns exactly. So there are still moments that can be told apart perfectly and follow each other exactly by the law of the whole. The imperfection only limits how many of them fit. -/
namespace Imperfect
open scoped InnerProductSpace ComplexConjugate
open Overall Instants OneTime ContinuousLinearMap

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] {G : Type*} [AddCommGroup G]

omit [CompleteSpace V] [AddCommGroup G] in
theorem entry {f : G → V →L[ℂ] V} {C : ℝ} (h : ∀ s, ‖f s‖ ≤ C) (v w : V) (s : G) : ‖⟪f s v, w⟫_ℂ‖ ≤ C * ‖v‖ * ‖w‖ :=
  (norm_inner_le_norm _ _).trans (by gcongr; exact (f s).le_of_opNorm_le (h s) v)

/-- The average of a list of operators over all times. -/
noncomputable def form (f : G → V →L[ℂ] V) (C : ℝ) (h : ∀ s, ‖f s‖ ≤ C) : V →L⋆[ℂ] V →L[ℂ] ℂ :=
  LinearMap.mkContinuous₂ (LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) (fun v w => overall fun s => ⟪f s v, w⟫_ℂ)
    (fun v v' w => by simp only [map_add, inner_add_left]; exact overall_add ⟨_, entry h v w⟩ ⟨_, entry h v' w⟩)
    (fun c v w => by simp only [map_smul, inner_smul_left]; exact overall_smul _ ⟨_, entry h v w⟩)
    (fun v w w' => by simp only [inner_add_right]; exact overall_add ⟨_, entry h v w⟩ ⟨_, entry h v w'⟩)
    (fun c v w => by simp only [inner_smul_right]; exact overall_smul _ ⟨_, entry h v w⟩)) C (fun v w => overall_le (entry h v w))

noncomputable def even (f : G → V →L[ℂ] V) (C : ℝ) (h : ∀ s, ‖f s‖ ≤ C) : V →L[ℂ] V := InnerProductSpace.continuousLinearMapOfBilin (form f C h)

theorem even_inner {f : G → V →L[ℂ] V} {C : ℝ} (h : ∀ s, ‖f s‖ ≤ C) (v w : V) : ⟪even f C h v, w⟫_ℂ = overall fun s => ⟪f s v, w⟫_ℂ := by
  rw [even, InnerProductSpace.continuousLinearMapOfBilin_apply]
  rfl

/-- If the operators of the list all do nearly the same as `M` to `v`, then so does the average. -/
theorem even_near {f : G → V →L[ℂ] V} {C : ℝ} (h : ∀ s, ‖f s‖ ≤ C) (M : V →L[ℂ] V) {v : V} {r : ℝ} (hr : ∀ s, ‖f s v - M v‖ ≤ r) : ‖even f C h v - M v‖ ≤ r := by
  have r0 : 0 ≤ r := (norm_nonneg _).trans (hr 0)
  set d := even f C h v - M v with hd
  have e : ⟪d, d⟫_ℂ = overall fun s : G => ⟪f s v - M v, d⟫_ℂ := by
    have : ∀ s : G, ⟪f s v - M v, d⟫_ℂ = ⟪f s v, d⟫_ℂ + -1 * ⟪M v, d⟫_ℂ := fun s => by rw [inner_sub_left]; ring
    simp only [this]
    rw [overall_add ⟨_, entry h v d⟩ ⟨_, fun _ => le_rfl⟩, overall_const, ← even_inner h, hd, inner_sub_left]
    ring
  have b : ‖⟪d, d⟫_ℂ‖ ≤ r * ‖d‖ := by
    rw [e]
    exact overall_le fun s => (norm_inner_le_norm _ _).trans (by gcongr; exact hr s)
  rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm] at b
  rcases (norm_nonneg d).eq_or_lt with z | z
  · rw [← z]; exact r0
  · nlinarith

/-- What the movement makes of the operator `M` in the time `s`, seen from the hand that turns evenly. For a perfect hand this is always `M`. -/
noncomputable def seen (go : ℝ → V →ₗᵢ[ℂ] V) (ω : ℝ) (M : V →L[ℂ] V) (s : ℝ) : V →L[ℂ] V :=
  conj (turn (ω * s)) • (go (-s)).toContinuousLinearMap ∘L M ∘L (go s).toContinuousLinearMap

variable {go : ℝ → V →ₗᵢ[ℂ] V} {ω : ℝ} {M : V →L[ℂ] V} {Ψ : V}

omit [CompleteSpace V] in
theorem seen_apply (s : ℝ) (v : V) : seen go ω M s v = conj (turn (ω * s)) • go (-s) (M (go s v)) := rfl

omit [CompleteSpace V] in
theorem conj_turn (θ : ℝ) : conj (turn θ) * turn θ = 1 := by rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, turn_norm]; simp

omit [CompleteSpace V] in
theorem seen_le (hM : ‖M‖ ≤ 1) (s : ℝ) : ‖seen go ω M s‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  rw [seen_apply, norm_smul, RCLike.norm_conj, turn_norm, one_mul, LinearIsometry.norm_map]
  simpa using M.le_of_opNorm_le hM (go s v)

/-- The even part of the hand `M`. -/
noncomputable def smooth (go : ℝ → V →ₗᵢ[ℂ] V) (ω : ℝ) (M : V →L[ℂ] V) (hM : ‖M‖ ≤ 1) : V →L[ℂ] V := even (seen go ω M) 1 (seen_le hM)

/-- **The even part turns exactly.** -/
theorem smooth_ticks (zero : ∀ v, go 0 v = v) (add : ∀ s t v, go (s + t) v = go s (go t v)) (hM : ‖M‖ ≤ 1) (t : ℝ) (v : V) : smooth go ω M hM (go t v) = turn (ω * t) • go t (smooth go ω M hM v) := by
  refine ext_inner_right ℂ fun w => ?_
  have back : ∀ x y, ⟪go t x, y⟫_ℂ = ⟪x, go (-t) y⟫_ℂ := fun x y => by
    conv_lhs => rw [show y = go t (go (-t) y) by rw [← add, add_neg_cancel, zero]]
    exact (go t).inner_map_map _ _
  have small : ∀ s, ‖conj (turn (ω * t)) * ⟪seen go ω M s v, go (-t) w⟫_ℂ‖ ≤ 1 * ‖v‖ * ‖go (-t) w‖ := fun s => by
    rw [norm_mul, RCLike.norm_conj, turn_norm, one_mul]
    exact entry (seen_le hM) v (go (-t) w) s
  have shift := overall_shift ⟨_, small⟩ t
  rw [inner_smul_left, back, smooth, even_inner, even_inner, ← overall_smul _ ⟨_, entry (seen_le hM) v (go (-t) w)⟩, ← shift]
  congr 1
  funext s
  rw [← back, seen_apply, seen_apply, map_smul, inner_smul_left, inner_smul_left, ← add, ← add, show t + -(s + t) = -s by ring, Complex.conj_conj, Complex.conj_conj, mul_add, turn_add]
  linear_combination -(turn (ω * s) * ⟪go (-s) (M (go (s + t) v)), w⟫_ℂ) * conj_turn (ω * t)

/-- The even part differs from the hand by no more than the hand is uneven. -/
theorem smooth_near (zero : ∀ v, go 0 v = v) (add : ∀ s t v, go (s + t) v = go s (go t v)) (hM : ‖M‖ ≤ 1) {ε : ℝ} (uneven : ∀ t v, ‖M (go t v) - turn (ω * t) • go t (M v)‖ ≤ ε * ‖v‖) (v : V) : ‖smooth go ω M hM v - M v‖ ≤ ε * ‖v‖ := by
  refine even_near (seen_le hM) M fun s => ?_
  have e : seen go ω M s v - M v = conj (turn (ω * s)) • go (-s) (M (go s v) - turn (ω * s) • go s (M v)) := by
    rw [seen_apply, map_sub, smul_sub, map_smul, smul_smul, conj_turn, one_smul, ← add, neg_add_cancel, zero]
  rw [e, norm_smul, RCLike.norm_conj, turn_norm, one_mul, LinearIsometry.norm_map]
  exact uneven s v

/-- **A time with sharp moments from clocks that are not perfect.** A universe never changes, up to a phase. `M` is a hand of size at most one, for instance the common hand of many clocks. It may turn unevenly: at any time it differs from an even hand by at most `ε`. The number `κ` says how far `M` is from an operator that can be exchanged with its opposite; it is `1 / N` for `N` separate clocks. Let `K` moments fit, `(K - 1) (κ + 4 ε + 2 ε²) < (‖M Ψ‖ - ε)²`.

* Then the state is exactly an equal sum of `K` moments that can be told apart perfectly.
* The movement of the whole takes each moment exactly to the next.
* At the moment `θ` the hand `M` points at `θ`, up to an error of `ε`.

So small imperfections of the clocks do not blur the time. They limit how many moments there are, to about `1 / (4 ε)`. -/
theorem emerges (one : ‖Ψ‖ = 1) (rest : ∀ t, ∃ p : ℂ, go t Ψ = p • Ψ) (zero : ∀ v, go 0 v = v) (add : ∀ s t v, go (s + t) v = go s (go t v)) (runs : ω ≠ 0) (hM : ‖M‖ ≤ 1)
    {ε : ℝ} (uneven : ∀ t v, ‖M (go t v) - turn (ω * t) • go t (M v)‖ ≤ ε * ‖v‖) (long : ε ≤ ‖M Ψ‖) {κ : ℝ} (hκ : 0 ≤ κ) (calm : ∀ v, ‖adjoint M v‖ ^ 2 ≤ ‖M v‖ ^ 2 + κ * ‖v‖ ^ 2)
    {K : ℕ} (hK : K ≠ 0) (fits : (K - 1 : ℝ) * (κ + 4 * ε + 2 * ε ^ 2) < (‖M Ψ‖ - ε) ^ 2) :
    ∃ Φ : ℝ → V, Orthonormal ℂ (fun k : Fin K => Φ (2 * Real.pi * (k : ℕ) / K)) ∧ Ψ = (((√K)⁻¹ : ℝ) : ℂ) • ∑ k : Fin K, Φ (2 * Real.pi * (k : ℕ) / K) ∧
      (∀ t, ∃ p : ℂ, ‖p‖ = 1 ∧ ∀ θ, go t (Φ θ) = p • Φ (θ + ω * t)) ∧
      ∃ s : ℝ, (1 - 1 / K) * √((‖M Ψ‖ - ε) ^ 2 - (K - 1) * (κ + 4 * ε + 2 * ε ^ 2)) ≤ s ∧ ∀ θ, ‖⟪Φ θ, M (Φ θ)⟫_ℂ - s * turn θ‖ ≤ ε := by
  have ε0 : 0 ≤ ε := by have := (norm_nonneg _).trans (uneven 0 Ψ); rwa [one, mul_one] at this
  set E := smooth go ω M hM with hE
  have near : ∀ v, ‖E v - M v‖ ≤ ε * ‖v‖ := smooth_near zero add hM uneven
  have ticks : ∀ t v, E (go t v) = turn (ω * t) • go t (E v) := smooth_ticks zero add hM
  have near' : ∀ v, ‖adjoint E v - adjoint M v‖ ≤ ε * ‖v‖ := fun v => by
    have a : ‖E - M‖ ≤ ε := opNorm_le_bound _ ε0 near
    have b : adjoint E v - adjoint M v = adjoint (E - M) v := by rw [map_sub]; rfl
    rw [b]
    exact (adjoint (E - M)).le_of_opNorm_le (by rwa [LinearIsometryEquiv.norm_map]) v
  have calm' : ∀ v, ‖adjoint E v‖ ^ 2 ≤ ‖E v‖ ^ 2 + (κ + 4 * ε + 2 * ε ^ 2) * ‖v‖ ^ 2 := fun v => by
    have a1 : ‖adjoint E v‖ ≤ ‖adjoint M v‖ + ε * ‖v‖ := by linarith [norm_sub_norm_le (adjoint E v) (adjoint M v), near' v]
    have a2 : ‖M v‖ ≤ ‖E v‖ + ε * ‖v‖ := by linarith [norm_sub_norm_le (M v) (E v), norm_sub_rev (M v) (E v), near v]
    have a3 : ‖adjoint M v‖ ≤ ‖v‖ := by simpa using (adjoint M).le_of_opNorm_le ((LinearIsometryEquiv.norm_map adjoint M).trans_le hM) v
    have a4 : ‖M v‖ ≤ ‖v‖ := by simpa using M.le_of_opNorm_le hM v
    have a5 := calm v
    have q : 0 ≤ ε * ‖v‖ := by positivity
    have b1 : ‖adjoint E v‖ ^ 2 ≤ ‖adjoint M v‖ ^ 2 + 2 * ε * ‖v‖ ^ 2 + ε ^ 2 * ‖v‖ ^ 2 := by
      calc _ ≤ (‖adjoint M v‖ + ε * ‖v‖) ^ 2 := by gcongr
        _ ≤ _ := by nlinarith [norm_nonneg v, mul_le_mul_of_nonneg_right a3 q]
    have b2 : ‖M v‖ ^ 2 ≤ ‖E v‖ ^ 2 + 2 * ε * ‖v‖ ^ 2 + ε ^ 2 * ‖v‖ ^ 2 := by
      have c : ‖M v‖ - ε * ‖v‖ ≤ ‖E v‖ := by linarith
      rcases le_total 0 (‖M v‖ - ε * ‖v‖) with d | d
      · have : (‖M v‖ - ε * ‖v‖) ^ 2 ≤ ‖E v‖ ^ 2 := by gcongr
        nlinarith [mul_le_mul_of_nonneg_right a4 q]
      · have : ‖M v‖ ^ 2 ≤ (ε * ‖v‖) ^ 2 := by gcongr; linarith
        nlinarith [sq_nonneg ‖E v‖, mul_nonneg ε0 (sq_nonneg ‖v‖)]
    linarith
  have len : (‖M Ψ‖ - ε) ^ 2 ≤ ‖E Ψ‖ ^ 2 := by
    have := near Ψ
    rw [one, mul_one] at this
    have c : ‖M Ψ‖ - ε ≤ ‖E Ψ‖ := by linarith [norm_sub_norm_le (M Ψ) (E Ψ), norm_sub_rev (M Ψ) (E Ψ)]
    have d : 0 ≤ ‖M Ψ‖ - ε := by linarith
    gcongr
  have m := moments one (turning one rest runs ticks) (by positivity) calm' hK (fits.trans_le len)
  simp only [mark_turn] at m
  have unit : ∀ θ, ‖instant E Ψ K (turn θ)‖ = 1 := fun θ => by
    have := (m.1.1 ⟨0, Nat.pos_of_ne_zero hK⟩)
    obtain ⟨p, hp⟩ := rest (θ / ω)
    have pn : ‖p‖ = 1 := by
      have := (go (θ / ω)).norm_map Ψ
      rwa [hp, norm_smul, one, mul_one] at this
    have f := follows (U := (go (θ / ω)).toContinuousLinearMap) (turn_norm (ω * (θ / ω))) (fun v => ticks _ v) hp K (turn 0)
    have g := congrArg norm f
    rw [LinearIsometry.coe_toContinuousLinearMap, LinearIsometry.norm_map, norm_smul, pn, one_mul, ← turn_add, zero_add, show ω * (θ / ω) = θ by field_simp] at g
    simp only [Nat.cast_zero, mul_zero, zero_div] at this
    rw [← g, this]
  refine ⟨fun θ => instant E Ψ K (turn θ), m.1, m.2.1, fun t => ?_, length E Ψ K, le_trans ?_ m.2.2.2, fun θ => ?_⟩
  · obtain ⟨p, hp⟩ := rest t
    refine ⟨p, ?_, fun θ => ?_⟩
    · have := (go t).norm_map Ψ
      rwa [hp, norm_smul, one, mul_one] at this
    · show go t (instant E Ψ K (turn θ)) = p • instant E Ψ K (turn (θ + ω * t))
      rw [turn_add]
      exact follows (U := (go t).toContinuousLinearMap) (turn_norm (ω * t)) (fun v => ticks t v) hp K (turn θ)
  · have k1 : (1 : ℝ) ≤ K := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hK
    have : (0 : ℝ) ≤ 1 - 1 / K := by rw [sub_nonneg, div_le_one (by linarith)]; exact k1
    gcongr
  · rw [← m.2.2.1 _ (turn_norm θ), ← inner_sub_right]
    refine (norm_inner_le_norm _ _).trans ?_
    rw [unit, one_mul, norm_sub_rev]
    simpa [unit] using near (instant E Ψ K (turn θ))

/-- **The same for a crowd of `N` clocks.** Each hand may turn unevenly by up to `ε`. If the pairs agree with `c` and `(K - 1) (1 / N + 4 ε + 2 ε²) < (√c - ε)²`, then there are `K` moments that can be told apart perfectly, the movement of the whole takes each exactly to the next, and the common hand shows them up to `ε`. -/
theorem crowd {ι : Type*} [Fintype ι] {a : ι → V →L[ℂ] V} (one : ‖Ψ‖ = 1) (rest : ∀ t, ∃ p : ℂ, go t Ψ = p • Ψ) (zero : ∀ v, go 0 v = v) (add : ∀ s t v, go (s + t) v = go s (go t v)) (runs : ω ≠ 0)
    (small : ∀ i, ‖a i‖ ≤ 1) (separate : Accord.Separate a) {ε : ℝ} (ε0 : 0 ≤ ε) (uneven : ∀ i t v, ‖a i (go t v) - turn (ω * t) • go t (a i v)‖ ≤ ε * ‖v‖) (long : ε ≤ √(Accord.accord a Ψ))
    {K : ℕ} (hK : K ≠ 0) (fits : (K - 1 : ℝ) * ((Fintype.card ι : ℝ)⁻¹ + 4 * ε + 2 * ε ^ 2) < (√(Accord.accord a Ψ) - ε) ^ 2) :
    ∃ Φ : ℝ → V, Orthonormal ℂ (fun k : Fin K => Φ (2 * Real.pi * (k : ℕ) / K)) ∧ Ψ = (((√K)⁻¹ : ℝ) : ℂ) • ∑ k : Fin K, Φ (2 * Real.pi * (k : ℕ) / K) ∧
      (∀ t, ∃ p : ℂ, ‖p‖ = 1 ∧ ∀ θ, go t (Φ θ) = p • Φ (θ + ω * t)) ∧
      ∃ s : ℝ, (1 - 1 / K) * √((√(Accord.accord a Ψ) - ε) ^ 2 - (K - 1) * ((Fintype.card ι : ℝ)⁻¹ + 4 * ε + 2 * ε ^ 2)) ≤ s ∧ ∀ θ, ‖⟪Φ θ, Accord.mean a (Φ θ)⟫_ℂ - s * turn θ‖ ≤ ε := by
  have len : ‖Accord.mean a Ψ‖ = √(Accord.accord a Ψ) := by rw [← Accord.mean_sq, Real.sqrt_sq (norm_nonneg _)]
  have together : ∀ t v, ‖Accord.mean a (go t v) - turn (ω * t) • go t (Accord.mean a v)‖ ≤ ε * ‖v‖ := fun t v => by
    have e : Accord.mean a (go t v) - turn (ω * t) • go t (Accord.mean a v) = (Fintype.card ι : ℂ)⁻¹ • ∑ i, (a i (go t v) - turn (ω * t) • go t (a i v)) := by
      rw [Accord.mean_apply, Accord.mean_apply, map_smul, map_sum, Finset.sum_sub_distrib, ← Finset.smul_sum, smul_sub, smul_comm (turn _)]
    rcases isEmpty_or_nonempty ι with h | h
    · rw [e]; simp; positivity
    have p : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
    rw [e, norm_smul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ p]
    refine (norm_sum_le_of_le _ fun i _ => uneven i t v).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← len] at long fits ⊢
  exact emerges one rest zero add runs (Accord.mean_le a small) together long (by positivity) (Accord.mean_calm a small separate) hK fits

#print axioms entry
#print axioms even_inner
#print axioms even_near
#print axioms seen_apply
#print axioms conj_turn
#print axioms seen_le
#print axioms smooth_ticks
#print axioms smooth_near
#print axioms emerges
#print axioms crowd
end Imperfect
