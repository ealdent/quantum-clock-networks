import Askedyes

/- **In every state without time inside of a black hole a body ages by the proper time of relativity.**

Here `Askedyes` is applied to a body at rest with the inner energy `H`. It can be an atom or a clock. By itself it follows the law `U`.

**What is proved** (`every_body`). `Ψ` is any solution of the equation without time. Ask any question about the body at the size `r - t` of the sphere, and see the other size of space through a window. The answer is the one of a mixture of black holes. In each of them the body begins in the state that is left at the first size of the sphere, and it is older by the proper time that relativity gives in this black hole (`aged`). The mass is `2 m = r + n / q ^ 2`. The error is the one of `Askedyes`.

`own_life` says why: the energy for one step of `s` is `H` times the pace of the proper time, so the law of the body, taken at the proper time, solves Schrödinger's equation of this black hole.

What this does not show. What `Askedyes` lists. The body does not move along the tube and does not change the black hole. The pace `1 / a` stands in the equation, so relativity is used and not derived. What is derived is that the state without time has the body at this age, with one age for each black hole. -/
namespace Askedbody
open scoped InnerProductSpace
open MeasureTheory Set OneTime ContinuousLinearMap Anyinside Everyinside Timeinside Bodyinside Askedsizes Askedall Askedevery Askedhole Askedyes Topology

/-- The proper time is continuous in the mass of the black hole. -/
theorem proper_cont (r : ℝ) {t : ℝ} (t0 : 0 ≤ t) : ContinuousOn (fun n => proper r n t) (Ioi 0) := fun n n0 => by
  have n0 : (0 : ℝ) < n := n0
  have pos : ∀ p : ℝ × ℝ, 0 < √(max (p.1 + p.2) (n / 2)) := fun p => Real.sqrt_pos.mpr (lt_max_of_lt_right (by linarith))
  have c : Continuous fun m : ℝ => ∫ x in (0 : ℝ)..t, √(r - x) / √(max (m + x) (n / 2)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun m x => √(r - x) / √(max (m + x) (n / 2))) (Continuous.div (by fun_prop) (by fun_prop) fun p => (pos p).ne') _ _
  refine (c.continuousAt.congr ?_).continuousWithinAt
  filter_upwards [Ioi_mem_nhds (show n / 2 < n by linarith)] with m hm
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [uIcc_of_le t0] at hx
  have : n / 2 ≤ m + x := by linarith [show n / 2 < m from hm, hx.1]
  show √(r - x) / √(max (m + x) (n / 2)) = √(r - x) / √(m + x)
  rw [max_eq_left this]

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

theorem left_places {κ q c₀ c₁ : ℝ} {g : ℝ → ℝ} (gc : Continuous g) {F : ℝ → W} (Fc : Continuous F) (s : ℝ) : Continuous fun n => left κ q c₀ c₁ g n s F :=
  col (f := fun n s => left κ q c₀ c₁ g n s F) (left_both gc (F := fun _ => F) (Fc.comp continuous_snd)) s

/-- What a body does by itself in the proper time of a known black hole is its life by Schrödinger's equation in this black hole. -/
theorem own_life {H : W →L[ℂ] W} {U : ℝ → W →L[ℂ] W} (Ut : ∀ t, HasDerivAt U (-(Complex.I • (H ∘L U t))) t) {r q n s : ℝ} (q0 : 0 < q) (n0 : 0 < n) (s0 : 0 ≤ s) (x : W) :
    HasDerivAt (fun s => U (proper r (n / q ^ 2) s) x) (-(Complex.I • q • (pace r s (n + q ^ 2 * s) • H) (U (proper r (n / q ^ 2) s) x))) s := by
  have q2 : 0 < q ^ 2 := by positivity
  refine (Dustroad.moves Ut (proper_moves (r := r) (div_pos n0 q2) s0) (hasDerivAt_const s x)).congr_deriv ?_
  rw [map_zero, add_zero, ← unit q0]
  show (q * pace r s (n + q ^ 2 * s)) • -(Complex.I • H (U (proper r (n / q ^ 2) s) x)) = -(Complex.I • q • pace r s (n + q ^ 2 * s) • H (U (proper r (n / q ^ 2) s) x))
  rw [smul_neg, smul_comm _ Complex.I, smul_smul q]

/-- **What a body has become inside of the black hole that the answer `k` names.** The path begins at `n`. The body begins in the state that the answer leaves at the first size of the sphere. Then it ages by the proper time of relativity in this black hole. -/
noncomputable def aged (U : ℝ → W →L[ℂ] W) (r κ δ c₀ c₁ : ℝ) (w : ℝ → ℝ) (F : ℝ → W) (k : ℤ) (n s : ℝ) : W :=
  U (proper r (n / unitOf κ δ k ^ 2) s) (left κ (unitOf κ δ k) c₀ c₁ (sight w δ) n 0 F)

/-- The energy of a body at rest with the inner energy `H`, for one unit by which the sphere shrinks. -/
noncomputable def calm (r : ℝ) (H : W →L[ℂ] W) : ℝ → ℝ → W →L[ℂ] W := fun s c => pace r s c • H

/-- The chance that the sizes of space are seen in the window and that the answer to `B` is yes, added up over the places of the window. -/
noncomputable def heard (w : ℝ → ℝ) (δ c₀ c₁ m₀ m₁ : ℝ) (B : W →L[ℂ] W) (F : ℝ → W) : ℝ := ∫ m in m₀..m₁, ∫ c in c₀..c₁, sight w δ (c - m) ^ 2 * ‖B (F c)‖ ^ 2

/-- The chance that the sizes of space are seen in the window, added up over the places. -/
noncomputable def there (w : ℝ → ℝ) (δ c₀ c₁ m₀ m₁ : ℝ) (F : ℝ → W) : ℝ := ∫ m in m₀..m₁, ∫ c in c₀..c₁, sight w δ (c - m) ^ 2 * ‖F c‖ ^ 2

/-- The chance of the answer `k` about the momentum, added up over the places. -/
noncomputable def named (w : ℝ → ℝ) (δ c₀ c₁ m₀ m₁ : ℝ) (k : ℤ) (F : ℝ → W) : ℝ := 1 / (4 * δ) * ∫ m in m₀..m₁, ‖part δ c₀ c₁ k (sight w δ) m F‖ ^ 2

/-- At the first size of the sphere the body is in the state that the answer leaves. -/
theorem aged_start {U : ℝ → W →L[ℂ] W} (U0 : U 0 = ContinuousLinearMap.id ℂ W) (r κ δ c₀ c₁ : ℝ) (w : ℝ → ℝ) (F : ℝ → W) (k : ℤ) (n : ℝ) :
    aged U r κ δ c₀ c₁ w F k n 0 = left κ (unitOf κ δ k) c₀ c₁ (sight w δ) n 0 F := by
  rw [aged, proper, intervalIntegral.integral_same, U0, ContinuousLinearMap.id_apply]

theorem aged_life {H : W →L[ℂ] W} {U : ℝ → W →L[ℂ] W} (Ut : ∀ t, HasDerivAt U (-(Complex.I • (H ∘L U t))) t) {r κ δ n s : ℝ} {k : ℤ} (q0 : 0 < unitOf κ δ k) (n0 : 0 < n) (s0 : 0 ≤ s) (c₀ c₁ : ℝ) (w : ℝ → ℝ) (F : ℝ → W) :
    HasDerivAt (aged U r κ δ c₀ c₁ w F k n) (-(Complex.I • unitOf κ δ k • calm r H s (n + unitOf κ δ k ^ 2 * s) (aged U r κ δ c₀ c₁ w F k n s))) s :=
  own_life Ut q0 n0 s0 _

theorem aged_cont {H : W →L[ℂ] W} {U : ℝ → W →L[ℂ] W} (Ut : ∀ t, HasDerivAt U (-(Complex.I • (H ∘L U t))) t) {r κ δ c₀ c₁ n₀ n₁ t : ℝ} {k : ℤ} {w : ℝ → ℝ} (wc : Continuous (sight w δ)) {F : ℝ → W} (Fc : Continuous F)
    (q0 : 0 < unitOf κ δ k) (n0 : 0 < n₀) (t0 : 0 ≤ t) : ContinuousOn (fun n => aged U r κ δ c₀ c₁ w F k n t) (Icc n₀ n₁) := by
  have q2 : 0 < unitOf κ δ k ^ 2 := pow_pos q0 2
  have Uc : Continuous U := continuous_iff_continuousAt.mpr fun t => (Ut t).continuousAt
  have p : ContinuousOn (fun n => proper r (n / unitOf κ δ k ^ 2) t) (Icc n₀ n₁) := (proper_cont r t0).comp (by fun_prop) fun n hn => div_pos (by linarith [hn.1]) q2
  exact (Uc.comp_continuousOn p).clm_apply (left_places wc Fc 0).continuousOn

variable [CompleteSpace W]

/-- **In every state without time inside of a black hole a body shows the proper time of relativity, in each black hole that the state contains.** The body is at rest and has the inner energy `H`. It can be an atom or a clock. By itself it follows the law `U`. The state `Ψ` is any solution of the equation without time, and nothing is asked of its edges.

At the size `b = r - t` of the sphere one asks a question `B` about the body, and for a place `c` in the range from `m₀` to `m₁`. The chance for yes is the one of a mixture. In it there is one black hole for each answer `k ∈ K` and each place. It has the unit `q = unitOf κ δ k > 0` of length along the tube and the mass `2 m = r + n / q ^ 2`. In each of them the body begins in the state that the same answer leaves at the first size of the sphere, and it has aged by the proper time that relativity gives in this black hole, from the first size to the size `b`.

The error is the one of `Askedyes.every_question`: a term that goes to zero if `κ` grows and `δ` is chosen for it, and the chance that the answer is not one of these black holes. -/
theorem every_body {H : W →L[ℂ] W} (hH : adjoint H = H) {U : ℝ → W →L[ℂ] W} (U0 : U 0 = ContinuousLinearMap.id ℂ W) (Ut : ∀ t, HasDerivAt U (-(Complex.I • (H ∘L U t))) t)
    {r T c₀ c₁ n₀ n₁ m₀ m₁ Q : ℝ} (T0 : 0 < T) (c0 : 0 < c₀) (near : c₀ < n₀) (far : n₁ + Q ^ 2 * T < c₁) (low : n₀ + Q ^ 2 * T ≤ m₀) (m01 : m₀ ≤ m₁) (high : m₁ ≤ n₁) {w w₁ w₂ : ℝ → ℝ} (W1 : Window 1 w w₁ w₂) :
    ∃ C δ₀ : ℝ, 0 ≤ C ∧ 0 < δ₀ ∧ ∀ κ δ, 0 < κ → 0 < δ → δ ≤ δ₀ → ∀ Ψ G : ℝ → ℝ → W, Timeless κ (calm r H) T c₀ c₁ Ψ G → ∀ N, (∀ s ∈ Icc 0 T, ∫ c in c₀..c₁, ‖Ψ s c‖ ^ 2 ≤ N) →
      ∀ t ∈ Icc 0 T, ∀ K : Finset ℤ, (∀ k ∈ K, 0 < k ∧ unitOf κ δ k ≤ Q) → ∀ B : W →L[ℂ] W,
        |heard w δ c₀ c₁ m₀ m₁ B (Ψ t) - ∑ k ∈ K, 1 / (4 * δ) * ∫ m in m₀..m₁, ‖B (aged U r κ δ c₀ c₁ w (Ψ 0) k (m - unitOf κ δ k ^ 2 * t) t)‖ ^ 2| ≤
          ‖B‖ ^ 2 * (C * N * (δ + 1 / (κ * δ ^ 2)) + (there w δ c₀ c₁ m₀ m₁ (Ψ t) - ∑ k ∈ K, named w δ c₀ c₁ m₀ m₁ k (Ψ t))) := by
  have wi := Bodyinside.within r hH (K := 0) (map_zero _)
  rw [alone] at wi
  obtain ⟨C, δ₀, C0, δp, main⟩ := every_question wi T0 c0 near far low m01 high W1
  refine ⟨C, δ₀, C0, δp, fun κ δ κ0 δ0 small Ψ G so N hN t ht K hK B => ?_⟩
  have pos : ∀ k ∈ K, 0 < unitOf κ δ k := fun k hk => by
    have : (0 : ℝ) < k := by exact_mod_cast (hK k hk).1
    have := Real.pi_pos
    unfold unitOf
    positivity
  exact main κ δ κ0 δ0 small Ψ G so N hN t ht K (fun k hk => ⟨(hK k hk).1.ne', by rw [abs_of_pos (pos k hk)]; exact (hK k hk).2⟩)
    (aged U r κ δ c₀ c₁ w (Ψ 0)) (fun k hk n hn => ⟨aged_start U0 _ _ _ _ _ _ _ _ _, fun s hs => aged_life Ut (pos k hk) (by linarith [hn.1]) hs.1 _ _ _ _⟩)
    (fun k hk => aged_cont Ut (sight_window W1 δ0).c (row so.whole 0) (pos k hk) (by linarith) ht.1) B

#print axioms proper_cont
#print axioms left_places
#print axioms own_life
#print axioms aged_start
#print axioms aged_life
#print axioms aged_cont
#print axioms every_body
end Askedbody
