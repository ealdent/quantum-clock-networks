import Seconddial
import Exactmarks

/- **In strong light the unchanging state fixes the law of matter with any finite number of levels.** Matter and one wave of true light are in one state with one exact energy. The coupling is sharp, and nothing is conserved by energy and coupling together. If the wave has enough quanta, every second law for the same state is a multiple of the true law, up to a number in the energy and up to a constant times its own error (`strong_law`). A second law that holds exactly is exactly a multiple (`exact_law`). There are such states (`states_with_one_law`). `Darkstate` shows that the condition on the coupling is needed, and `Faintlaws` shows that enough quanta are needed. -/
namespace Stronglaw
open ContinuousLinearMap Nearnumber Wavedial Wavecourse Mustturn Onehistory Levelscourse Coursefixes Seconddial
open OneTime (turn turn_norm)

/-- The size of the difference, from the bound along the course. -/
theorem size_bound {c p x y j Δ : ℝ} (c0 : 0 < c) (big : 1 / 2 ≤ p) (x0 : 0 ≤ x) (hy : y ≤ c / 4) (fin : c * p * x ≤ y * x + 2 * j * Δ) : x ≤ 8 * j / c * Δ := by
  have a := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left big c0.le) x0
  have b := mul_le_mul_of_nonneg_right hy x0
  rw [div_mul_eq_mul_div, le_div_iff₀ c0]
  linarith

theorem first_part {a Δ s : ℝ} (a0 : 0 ≤ a * Δ) (s0 : 0 < s) : a * Δ ≤ a * (1 + 1 / s) * Δ := by
  have : 0 ≤ a * Δ * (1 / s) := by positivity
  linarith

theorem second_part {a Δ s x : ℝ} (a0 : 0 ≤ a * Δ) (s0 : 0 < s) (h : s * x ≤ a * Δ) : x ≤ a * (1 + 1 / s) * Δ := by
  have : x ≤ a * Δ * (1 / s) := by rw [mul_one_div, le_div_iff₀ s0]; linarith
  linarith

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] [FiniteDimensional ℂ W]

/-- **In strong light the state fixes the law.** The matter has finitely many levels, the energy `h` and the coupling `d`. No nilpotent quantity is conserved by `d`, and nothing is conserved by `h` and `d` together. One wave has the frequency `f`. Its field has a strength between `σ₀` and `σ₁`. Then there are a number `N₀` of quanta and a constant `C` with the following property. Take any state with one exact energy `E` and with at least `N₀` quanta, and any second law that fails in this state by at most `Δ`. With `t = f' / f`, the second law is `t` times the true one, up to a number in the energy and up to the error `C Δ`. Neither `N₀` nor `C` depends on the state or on the second law. -/
theorem strong_law {h d : W →L[ℂ] W} (self : adjoint h = h) (sym : adjoint d = d) (sharp : Sharp d) (free : Nothing h d) {f σ₀ σ₁ : ℝ} (f0 : 0 < f) (σ0 : 0 < σ₀) :
    ∃ N₀ C : ℝ, 0 ≤ C ∧ ∀ (l E : ℝ) (φ : ℕ → W), N₀ ≤ E / f → l * √(E / f) ∈ Set.Icc σ₀ σ₁ → Still f h ((l : ℂ) • d) E φ →
      ∀ (f' E' : ℝ) (h' d' : W →L[ℂ] W) (Δ : ℝ), adjoint d' = d' → 0 ≤ Δ → Second l f' E' h' d' φ Δ →
        ‖h' - ((f' / f : ℝ) : ℂ) • h - ((E' - f' / f * E : ℝ) : ℂ) • 1‖ ≤ C * Δ ∧ ‖d' - ((f' / f : ℝ) : ℂ) • d‖ ≤ C * Δ := by
  set G := |2 * σ₁| * ‖d‖ with hG
  have G0 : 0 ≤ G := by positivity
  obtain ⟨V, K, Q, g⟩ := Exactmarks.good (W := W) f0 (norm_nonneg h) G0
  obtain ⟨C, C0, near⟩ := near_number (W := W) f0 (norm_nonneg h) G0 6
  obtain ⟨S, S0, add⟩ := squares_add
  obtain ⟨c, c0, fixes⟩ := course_fixes (σ₁ := σ₁) self sym f0 σ0 sharp free
  have K0 := g.K0
  have Q0 := g.Q0
  set P := 2 * Real.pi / f with hP
  have P0 : 0 < P := by positivity
  set B := 3 * K * P + 2 * C * (2 * S + 32) with hB
  have B0 : 0 ≤ B := by positivity
  obtain ⟨m, hm⟩ := exists_nat_gt (8 * B / c + 3 * Q)
  set J := m + 2 with hJ
  have j0 : (0 : ℝ) < J := by rw [hJ]; positivity
  have J2 : 2 ≤ J := by omega
  have jm : 8 * B / c + 3 * Q < J := hm.trans_le (by rw [hJ]; push_cast; linarith)
  have q1 : 0 ≤ 8 * B / c := by positivity
  refine ⟨J, 8 * J / c * (1 + 1 / σ₀), by positivity, fun l E φ le hσ s f' E' h' d' Δ sym' Δ0 ⟨r, rule, hr⟩ => ?_⟩
  set N := E / f with hN
  have N0 : 0 < N := j0.trans_le le
  have j1 : (1 : ℝ) ≤ J := by exact_mod_cast (by omega : 1 ≤ J)
  have N1 : 1 ≤ N := j1.trans le
  have E0 : 0 ≤ E := by
    have := mul_pos N0 f0
    rw [hN, div_mul_cancel₀ _ f0.ne'] at this
    exact this.le
  have root0 : 0 < √N := Real.sqrt_pos.mpr N0
  have l0 : 0 < l := pos_of_mul_pos_left (σ0.trans_le hσ.1) root0.le
  have root : √(N + 1) ≤ 2 * √N := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt N0.le]
    linarith
  have scale : ∀ A : W →L[ℂ] W, ‖(l : ℂ) • A‖ * √(N + 1) ≤ 2 * (l * √N) * ‖A‖ := fun A => by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg l0.le]
    have := mul_le_mul_of_nonneg_left root (by positivity : 0 ≤ l * ‖A‖)
    linarith
  have hG' : ‖(l : ℂ) • d‖ * √(E / f + 1) ≤ G := (scale d).trans (mul_le_mul_of_nonneg_right ((by linarith [hσ.2] : 2 * (l * √N) ≤ 2 * σ₁).trans (le_abs_self _)) (norm_nonneg d))
  obtain ⟨-, tells, ψ, start, -, sol, close⟩ := g.all h d l E φ J self sym le_rfl hG' s J2 le
  have nr : Near N C φ := near h _ E φ E0 s le_rfl hG'
  set ε := 1 / N + 1 / (J : ℝ) ^ 2 with hε
  have ε0 : 0 ≤ ε := by positivity
  have εJ : ε ≤ 2 / J := by
    have a : 1 / N ≤ 1 / J := one_div_le_one_div_of_le j0 le
    have b : 1 / (J : ℝ) ^ 2 ≤ 1 / J := one_div_le_one_div_of_le j0 (by nlinarith)
    have : 2 / (J : ℝ) = 1 / J + 1 / J := by ring
    linarith
  have Bε : B * ε ≤ c / 4 := by
    refine (mul_le_mul_of_nonneg_left εJ B0).trans ?_
    have : 8 * B / c ≤ J := by linarith
    rw [div_le_iff₀ c0] at this
    rw [← mul_div_assoc, div_le_iff₀ j0]
    linarith
  have Qε : Q * ε ≤ 3 / 4 := by
    refine (mul_le_mul_of_nonneg_left εJ Q0).trans ?_
    rw [← mul_div_assoc, div_le_iff₀ j0]
    linarith
  -- the course is not small
  have big : 1 / 2 ≤ ‖ψ 0‖ := by
    have k := (abs_le.mp (tells.even 0 (by omega))).1
    rw [left_size (by omega), Nat.cast_zero, zero_mul, ← start] at k
    by_contra lt
    push_neg at lt
    have sq := pow_lt_pow_left₀ lt (norm_nonneg (ψ 0)) two_ne_zero
    norm_num at sq
    linarith
  -- the difference of the two laws
  set u := f' / f with hu
  set M := h' - (u : ℂ) • h - ((E' - u * E : ℝ) : ℂ) • (1 : W →L[ℂ] W) with hM
  set D := d' - (u : ℂ) • d with hD
  have symD : adjoint D = D := by rw [hD, map_sub, LinearIsometryEquiv.map_smulₛₗ, sym, sym', Complex.conj_ofReal]
  have left := difference sym f0.ne' s rule
  rw [← hu, ← hM, ← hD] at left
  set L : (W →L[ℂ] W) × (W →L[ℂ] W) := (M, ((l * √N : ℝ) : ℂ) • D) with hL
  have D2 : l * √N * ‖D‖ ≤ ‖L‖ := by
    have := norm_snd_le L
    rwa [hL, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at this
  have restD : ∀ θ, ‖rest N J ((l : ℂ) • D) φ θ‖ ≤ 2 * ‖L‖ * C * (2 * S + 32) * ε := fun θ => rest_small nr N0 C0 ((scale D).trans (by linarith)) J2 le (add _ _) S0 θ
  have small : ∀ t ∈ Set.Ioo 0 P, ‖over f t (ψ t) L‖ ≤ B * ε * ‖L‖ + 2 * J * Δ := fun t ht => by
    have a : ‖over f t (view N J φ (f * t)) L‖ ≤ 2 * J * Δ + 2 * ‖L‖ * C * (2 * S + 32) * ε := by
      rw [hL, on_dial symD left]
      refine (norm_sub_le _ _).trans (add_le_add ?_ (restD _))
      rw [norm_neg]
      exact rest_sum Δ0 hr N J _
    have b : ‖turn (-E * t) • view N J φ (f * t) - ψ t‖ ≤ K * ε * P := (close t ht.1.le).trans (mul_le_mul_of_nonneg_left ht.2.le (by positivity))
    refine (over_course (turn_norm _) a b).trans (le_of_eq ?_)
    rw [hB]
    ring
  have fin := fixes _ hσ ψ sol L _ small
  have all := size_bound c0 big (norm_nonneg L) Bε fin
  refine ⟨((norm_fst_le L).trans all).trans (first_part (by positivity) σ0), second_part (by positivity) σ0 ?_⟩
  exact (mul_le_mul_of_nonneg_right hσ.1 (norm_nonneg D)).trans (D2.trans all)

/-- **The exact case.** If the second law holds exactly, then it is exactly a multiple of the true law, up to a number in the energy. The multiple is the unit of time. -/
theorem exact_law {h d : W →L[ℂ] W} (self : adjoint h = h) (sym : adjoint d = d) (sharp : Sharp d) (free : Nothing h d) {f σ₀ σ₁ : ℝ} (f0 : 0 < f) (σ0 : 0 < σ₀) :
    ∃ N₀ : ℝ, ∀ (l E : ℝ) (φ : ℕ → W), N₀ ≤ E / f → l * √(E / f) ∈ Set.Icc σ₀ σ₁ → Still f h ((l : ℂ) • d) E φ →
      ∀ (f' E' : ℝ) (h' d' : W →L[ℂ] W), adjoint d' = d' → Still f' h' ((l : ℂ) • d') E' φ →
        ∃ t : ℝ, f' = t * f ∧ h' = (t : ℂ) • h + ((E' - t * E : ℝ) : ℂ) • 1 ∧ d' = (t : ℂ) • d := by
  obtain ⟨N₀, C, C0, k⟩ := strong_law (σ₁ := σ₁) self sym sharp free f0 σ0
  refine ⟨N₀, fun l E φ le hσ s f' E' h' d' sym' s' => ⟨f' / f, (div_mul_cancel₀ _ f0.ne').symm, ?_⟩⟩
  have adj : adjoint ((l : ℂ) • d') = (l : ℂ) • d' := by rw [LinearIsometryEquiv.map_smulₛₗ, sym', Complex.conj_ofReal]
  obtain ⟨a, b⟩ := k l E φ le hσ s f' E' h' d' 0 sym' le_rfl ⟨fun _ => 0, fun n => by rw [add_zero, s'.rule n, adj], fun B => by simp⟩
  rw [mul_zero] at a b
  have a' := norm_le_zero_iff.mp a
  have b' := norm_le_zero_iff.mp b
  exact ⟨by rw [← sub_eq_zero, ← a']; abel, sub_eq_zero.mp b'⟩

/-- **There are such states.** For every small enough strength `l` of a single quantum there is a state with one exact energy that has only one law: every second law that holds exactly in this state is a multiple of the true one, up to a number in the energy. -/
theorem states_with_one_law [Nontrivial W] {h d : W →L[ℂ] W} (self : adjoint h = h) (sym : adjoint d = d) (sharp : Sharp d) (free : Nothing h d) {f : ℝ} (f0 : 0 < f) :
    ∃ l₀ : ℝ, 0 < l₀ ∧ ∀ l, 0 < l → l ≤ l₀ → ∃ (E : ℝ) (φ : ℕ → W), Still f h ((l : ℂ) • d) E φ ∧
      ∀ (f' E' : ℝ) (h' d' : W →L[ℂ] W), adjoint d' = d' → Still f' h' ((l : ℂ) • d') E' φ →
        ∃ t : ℝ, f' = t * f ∧ h' = (t : ℂ) • h + ((E' - t * E : ℝ) : ℂ) • 1 ∧ d' = (t : ℂ) • d := by
  obtain ⟨a, b, l₁, a0, b0, l10, states⟩ := Onewave.there_are f0 self d
  obtain ⟨N₀, one⟩ := exact_law (σ₁ := √b) self sym sharp free f0 (Real.sqrt_pos.mpr a0)
  refine ⟨min l₁ √(a / (|N₀| + 1)), lt_min l10 (Real.sqrt_pos.mpr (by positivity)), fun l l0 le => ?_⟩
  obtain ⟨E, φ, s, low, high⟩ := states l l0 (le.trans (min_le_left _ _))
  have sq : l ^ 2 * (|N₀| + 1) ≤ a := by
    have k := (Real.le_sqrt l0.le (by positivity)).mp (le.trans (min_le_right _ _))
    rwa [le_div_iff₀ (by positivity)] at k
  have many : N₀ ≤ E / f := by
    have := le_of_mul_le_mul_left (sq.trans low) (by positivity : 0 < l ^ 2)
    linarith [le_abs_self N₀]
  have root : l * √(E / f) = √(l ^ 2 * (E / f)) := by rw [Real.sqrt_mul (sq_nonneg l), Real.sqrt_sq l0.le]
  exact ⟨E, φ, s, one l E φ many (by rw [root]; exact ⟨Real.sqrt_le_sqrt low, Real.sqrt_le_sqrt high⟩) s⟩

#print axioms size_bound
#print axioms first_part
#print axioms second_part
#print axioms strong_law
#print axioms exact_law
#print axioms states_with_one_law
end Stronglaw
