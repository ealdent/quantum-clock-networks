import Stilled
import Mathlib.Analysis.InnerProductSpace.Adjoint

/- **No moment is special.** In a state in which nothing changes, a clock cannot show one moment with a high probability. The file proves this from the following. Let a motion push a phase that belongs to the reading of the clocks forward, so that after some time it has the opposite sign. In a state that the motion does not change, the mean of this phase then has to be zero. If this holds for several phases, no stretch of readings can have a large probability. -/
namespace Impartial
open Dials Joined Stilled
open Filter Topology
open scoped InnerProductSpace ComplexConjugate

section numbers
theorem phase_near (x : ℝ) : ‖Complex.exp (x * Complex.I) - 1‖ ≤ |x| := by
  have e : ‖Complex.exp (x * Complex.I) - 1‖ ^ 2 = 2 * (1 - Real.cos x) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.one_re, Complex.one_im]
    linarith [Real.sin_sq_add_cos_sq x]
  refine (sq_le_sq₀ (norm_nonneg _) (abs_nonneg _)).mp ?_
  rw [e, sq_abs]
  linarith [Real.one_sub_sq_div_two_le_cos (x := x)]

theorem turn_near (x y : ℝ) : ‖turn x - turn y‖ ≤ 2 * Real.pi * |x - y| := by
  have h : turn x - turn y = turn y * (Complex.exp ((2 * Real.pi * (x - y) : ℝ) * Complex.I) - 1) := by
    rw [mul_sub, mul_one, turn, turn, ← Complex.exp_add]
    congr 2
    push_cast; ring
  rw [h, norm_mul, turn_norm, one_mul]
  refine (phase_near _).trans_eq ?_
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]

theorem turn_half : turn (1 / 2) = -1 := by
  rw [turn, show (2 * Real.pi * ((1 / 2 : ℝ) : ℂ) * Complex.I) = Real.pi * Complex.I by push_cast; ring, Complex.exp_pi_mul_I]

theorem turn_front {x : ℝ} (h : |x| ≤ 1 / 8) : 1 / 2 ≤ (turn x).re := by
  have e : (turn x).re = Real.cos (2 * Real.pi * x) := by
    rw [turn, show (2 * Real.pi * x * Complex.I : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_ofReal_mul_I_re]
  rw [e]
  have b : |2 * Real.pi * x| ≤ 1 := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    nlinarith [Real.pi_le_four, Real.pi_pos, abs_nonneg x]
  have c := Real.one_sub_sq_div_two_le_cos (x := 2 * Real.pi * x)
  have d : (2 * Real.pi * x) ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) b
  linarith

variable {D : Type*} [Fintype D] {p a : D → ℝ} {n : ℕ} {q ε ℓ : ℝ}

/-- **If several phases have the mean zero, no stretch has a large probability.** -/
theorem stretch (p0 : ∀ d, 0 ≤ p d) (p1 : ∑ d, p d = 1) (n0 : 0 < n) (ε0 : 0 ≤ ε) (h : ∀ k : ℕ, 0 < k → k < n → ‖∑ d, (p d : ℂ) * turn (k * q * a d)‖ ≤ ε) (q0 : 0 ≤ q) (hq : n * q * ℓ ≤ 1 / 8) (z : ℝ) [DecidablePred fun d => |a d - z| ≤ ℓ] :
    ∑ d ∈ Finset.univ.filter (fun d => |a d - z| ≤ ℓ), p d ≤ 4 / n + 4 * ε := by
  have N0 : (0 : ℝ) < n := by exact_mod_cast n0
  let F : ℤ → ℂ := fun j => ∑ d, (p d : ℂ) * turn (j * q * a d)
  have F0 : F 0 = 1 := by
    simp only [F, Int.cast_zero, zero_mul, show turn 0 = 1 by simpa using turn_int 0, mul_one]
    exact_mod_cast p1
  have Fc : ∀ j, F (-j) = conj (F j) := fun j => by
    simp only [F, map_sum, map_mul, Complex.conj_ofReal, turn_conj]
    refine Finset.sum_congr rfl fun d _ => ?_
    congr 2; push_cast; ring
  have Fs : ∀ k ∈ Finset.range n, ∀ l ∈ Finset.range n, ‖F ((l : ℤ) - k)‖ ≤ if k = l then 1 else ε := fun k hk l hl => by
    rw [Finset.mem_range] at hk hl
    split_ifs with e
    · rw [e, sub_self, F0, norm_one]
    · rcases lt_or_gt_of_ne e with o | o
      · have := h (l - k) (by omega) (by omega)
        rw [show ((l : ℤ) - k) = ((l - k : ℕ) : ℤ) by omega]
        simpa only [F, Int.cast_natCast] using this
      · have := h (k - l) (by omega) (by omega)
        rw [show ((l : ℤ) - k) = -((k - l : ℕ) : ℤ) by omega, Fc, RCLike.norm_conj]
        simpa only [F, Int.cast_natCast] using this
  let G : D → ℂ := fun d => ∑ k ∈ Finset.range n, turn (k * q * (a d - z))
  have sq : ∀ d, ((‖G d‖ ^ 2 : ℝ) : ℂ) = ∑ k ∈ Finset.range n, ∑ l ∈ Finset.range n, turn (-(((l : ℤ) - k : ℤ) * q * z)) * turn (((l : ℤ) - k : ℤ) * q * a d) := fun d => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [turn_conj, ← turn_add, ← turn_add]
    congr 1; push_cast; ring
  have mean : ((∑ d, p d * ‖G d‖ ^ 2 : ℝ) : ℂ) = ∑ k ∈ Finset.range n, ∑ l ∈ Finset.range n, turn (-(((l : ℤ) - k : ℤ) * q * z)) * F ((l : ℤ) - k) := by
    rw [Complex.ofReal_sum]
    simp only [Complex.ofReal_mul, sq, F, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun d _ => by ring
  have up : ∑ d, p d * ‖G d‖ ^ 2 ≤ n + n ^ 2 * ε := by
    have t : ‖((∑ d, p d * ‖G d‖ ^ 2 : ℝ) : ℂ)‖ ≤ ∑ k ∈ Finset.range n, ∑ l ∈ Finset.range n, ((if k = l then 1 else 0) + ε) := by
      rw [mean]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => (norm_sum_le _ _).trans (Finset.sum_le_sum fun l hl => ?_))
      rw [norm_mul, turn_norm, one_mul]
      refine (Fs k hk l hl).trans ?_
      split_ifs <;> linarith
    rw [Complex.norm_real, Real.norm_eq_abs] at t
    refine (le_abs_self _).trans (t.trans_eq ?_)
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [Finset.sum_congr rfl fun k hk => if_pos hk]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  have low : ∀ d, |a d - z| ≤ ℓ → (n / 2 : ℝ) ≤ ‖G d‖ := fun d hd => by
    refine le_trans ?_ (Complex.re_le_norm _)
    show _ ≤ (∑ k ∈ Finset.range n, turn (k * q * (a d - z))).re
    rw [Complex.re_sum]
    calc (n / 2 : ℝ) = ∑ k ∈ Finset.range n, (1 / 2 : ℝ) := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      _ ≤ _ := Finset.sum_le_sum fun k hk => turn_front (by
        have k1 : (k : ℝ) ≤ n := by exact_mod_cast (Finset.mem_range.mp hk).le
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ k * q)]
        exact (mul_le_mul (mul_le_mul_of_nonneg_right k1 q0) hd (abs_nonneg _) (by positivity)).trans hq)
  have part : (n / 2 : ℝ) ^ 2 * ∑ d ∈ Finset.univ.filter (fun d => |a d - z| ≤ ℓ), p d ≤ ∑ d, p d * ‖G d‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun d hd => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun d _ _ => mul_nonneg (p0 d) (sq_nonneg _))
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (low d (Finset.mem_filter.mp hd).2) 2) (p0 d)
  have all := part.trans up
  have r : (n / 2 : ℝ) ^ 2 * (4 / n + 4 * ε) = n + n ^ 2 * ε := by field_simp; ring
  rw [← r] at all
  exact le_of_mul_le_mul_left all (by positivity)
end numbers

section swing
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (U : Motion V)

/-- **A phase that the motion turns around has the mean zero** in a state in which nothing changes. -/
theorem swing {Φ : V} (Φ1 : ‖Φ‖ = 1) {κ : ℝ} (st : Still U κ Φ) (E : V →L[ℂ] V) (hE : ∀ Ψ, ‖E Ψ‖ ≤ ‖Ψ‖) (s : ℝ) {ε : ℝ} (h : ‖E (U.go s Φ) + U.go s (E Φ)‖ ≤ ε) : ‖⟪Φ, E Φ⟫_ℂ‖ ≤ ε / 2 + κ * |s| := by
  obtain ⟨e, -, all⟩ := st
  set z := Complex.exp (-Complex.I * (e * s : ℝ))
  have z1 : ‖z‖ = 1 := by
    simp only [z]
    rw [show -Complex.I * ((e * s : ℝ) : ℂ) = ((-(e * s) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have zz : conj z * z = 1 := by rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, z1]; norm_num
  set r := U.go s Φ - z • Φ
  have hr : ‖r‖ ≤ κ * |s| := all s
  have sp : U.go s Φ = z • Φ + r := by simp only [r]; abel
  have u1 : ‖U.go s Φ‖ = 1 := ((U.go s).norm_map _).trans Φ1
  have one : ⟪U.go s Φ, E (U.go s Φ)⟫_ℂ = ⟪U.go s Φ, E (U.go s Φ) + U.go s (E Φ)⟫_ℂ - ⟪Φ, E Φ⟫_ℂ := by
    rw [inner_add_right, (U.go s).inner_map_map, add_sub_cancel_right]
  have two : ⟪U.go s Φ, E (U.go s Φ)⟫_ℂ = ⟪Φ, E Φ⟫_ℂ + (⟪z • Φ, E r⟫_ℂ + ⟪r, E (U.go s Φ)⟫_ℂ) := by
    conv_lhs => rw [show ⟪U.go s Φ, E (U.go s Φ)⟫_ℂ = ⟪z • Φ + r, E (U.go s Φ)⟫_ℂ by rw [← sp], inner_add_left]
    rw [← add_assoc]
    congr 1
    conv_lhs => rw [sp]
    rw [map_add, inner_add_right, map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, zz, one_mul]
  have sum : 2 * ⟪Φ, E Φ⟫_ℂ = ⟪U.go s Φ, E (U.go s Φ) + U.go s (E Φ)⟫_ℂ - (⟪z • Φ, E r⟫_ℂ + ⟪r, E (U.go s Φ)⟫_ℂ) := by
    linear_combination one - two
  have n1 : ‖⟪U.go s Φ, E (U.go s Φ) + U.go s (E Φ)⟫_ℂ‖ ≤ ε := (norm_inner_le_norm _ _).trans (by rwa [u1, one_mul])
  have n2 : ‖⟪z • Φ, E r⟫_ℂ‖ ≤ κ * |s| := (norm_inner_le_norm _ _).trans (by rw [norm_smul, z1, Φ1, one_mul, one_mul]; exact (hE r).trans hr)
  have n3 : ‖⟪r, E (U.go s Φ)⟫_ℂ‖ ≤ κ * |s| := (norm_inner_le_norm _ _).trans (by
    calc ‖r‖ * ‖E (U.go s Φ)‖ ≤ ‖r‖ * 1 := mul_le_mul_of_nonneg_left ((hE _).trans_eq u1) (norm_nonneg _)
      _ ≤ _ := by rw [mul_one]; exact hr)
  have t : 2 * ‖⟪Φ, E Φ⟫_ℂ‖ ≤ ε + (κ * |s| + κ * |s|) := by
    calc 2 * ‖⟪Φ, E Φ⟫_ℂ‖ = ‖2 * ⟪Φ, E Φ⟫_ℂ‖ := by rw [norm_mul, Complex.norm_two]
      _ ≤ _ := by rw [sum]; exact (norm_sub_le _ _).trans (add_le_add n1 ((norm_add_le _ _).trans (add_le_add n2 n3)))
  linarith

theorem still_up {κ κ' : ℝ} {Φ : V} (st : Still U κ Φ) (h : κ ≤ κ') : Still U κ' Φ := by
  obtain ⟨e, ⟨χ, hχ, d⟩, all⟩ := st
  exact ⟨e, ⟨χ, hχ.trans h, d⟩, fun s => (all s).trans (mul_le_mul_of_nonneg_right h (abs_nonneg _))⟩

/-- The question whether the motion turns a phase around. -/
noncomputable def turns (E : V →L[ℂ] V) (s : ℝ) : V →L[ℂ] V := E.comp (U.go s).toContinuousLinearMap + (U.go s).toContinuousLinearMap.comp E

/-- In a history in which the phase is sharp at each moment, the answer is small. -/
theorem turns_small (E : V →L[ℂ] V) {s t : ℝ} {x : V} {z z' : ℂ} (hz : z' + z = 0) {ε : ℝ} (h : ‖E (U.go t x) - z • U.go t x‖ ≤ ε) (h' : ‖E (U.go (s + t) x) - z' • U.go (s + t) x‖ ≤ ε) : ‖turns U E s (U.go t x)‖ ≤ 2 * ε := by
  have e : turns U E s (U.go t x) = (E (U.go (s + t) x) - z' • U.go (s + t) x) + U.go s (E (U.go t x) - z • U.go t x) := by
    show E (U.go s (U.go t x)) + U.go s (E (U.go t x)) = _
    rw [map_sub, map_smul, U.add]
    have : z' • U.go s (U.go t x) + z • U.go s (U.go t x) = 0 := by rw [← add_smul, hz, zero_smul]
    linear_combination (norm := module) this
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [(U.go s).norm_map]
  linarith
/-- A bound at each moment gives a bound for the sum over all moments. -/
theorem flat (O : V →L[ℂ] V) (x : V) {T C : ℝ} (T0 : 0 ≤ T) (hC : T * C ^ 2 ≤ 1) (bound : ∀ t ∈ Set.Icc 0 T, ‖O (U.go t x)‖ ≤ C) : ∫ t in (0 : ℝ)..T, ‖O (U.go t x)‖ ^ 2 ≤ 1 := by
  have i := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (g := fun _ => C ^ 2) T0 (((O.continuous.comp (U.flows x)).norm.pow 2).intervalIntegrable 0 T) intervalIntegrable_const fun t ht => pow_le_pow_left₀ (norm_nonneg _) (bound t ht) 2
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at i
  exact i.trans hC

/-- The theorem on long histories, for one question and two families of questions. -/
theorem still_parts [CompleteSpace V] {I J : Type*} [Fintype I] [Fintype J] {x : V} {κ η T : ℝ} (κ0 : 0 < κ) (η0 : 0 < η) (hT : long κ η 1 (Fintype.card (Option (I ⊕ J))) ≤ T) (A : V →L[ℂ] V) (B : I → V →L[ℂ] V) (C : J → V →L[ℂ] V) (x1 : ‖x‖ = 1)
    (hA : ∫ t in (0 : ℝ)..T, ‖A (U.go t x)‖ ^ 2 ≤ 1) (hB : ∀ i, ∫ t in (0 : ℝ)..T, ‖B i (U.go t x)‖ ^ 2 ≤ 1) (hC : ∀ j, ∫ t in (0 : ℝ)..T, ‖C j (U.go t x)‖ ^ 2 ≤ 1) :
    ∃ Φ : V, ‖Φ‖ = 1 ∧ Still U κ Φ ∧ ‖A Φ‖ ^ 2 ≤ η ∧ (∀ i, ‖B i Φ‖ ^ 2 ≤ η) ∧ ∀ j, ‖C j Φ‖ ^ 2 ≤ η := by
  obtain ⟨Φ, Φ1, st, o⟩ := still_part U x κ0 η0 one_pos hT (fun o : Option (I ⊕ J) => o.elim A (Sum.elim B C)) x1 fun o => by
    rcases o with _ | i | j
    exacts [hA, hB i, hC j]
  exact ⟨Φ, Φ1, st, o none, fun i => o (some (Sum.inl i)), fun j => o (some (Sum.inr j))⟩
end swing

section pulled
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X] (j : X →ₗᵢ[ℂ] X) (P : X →L[ℂ] X)

/-- An operator, brought back with the adjoint of `j`. -/
noncomputable def pulled : X →L[ℂ] X := (ContinuousLinearMap.adjoint j.toContinuousLinearMap).comp P

theorem back_le (x : X) : ‖ContinuousLinearMap.adjoint j.toContinuousLinearMap x‖ ≤ ‖x‖ := by
  have h := ContinuousLinearMap.le_of_opNorm_le (ContinuousLinearMap.adjoint j.toContinuousLinearMap) (c := 1) (by rw [LinearIsometryEquiv.norm_map]; exact LinearIsometry.norm_toContinuousLinearMap_le _) x
  rwa [one_mul] at h

theorem pulled_le (x : X) : ‖pulled j P x‖ ≤ ‖P x‖ := back_le j _

theorem pulled_mean (x : X) : ⟪x, pulled j P x⟫_ℂ = ⟪j x, P x⟫_ℂ := by
  rw [pulled, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
  rfl

theorem pulled_near (z : ℂ) (x : X) : ‖pulled j P x - z • x‖ ≤ ‖P x - z • j x‖ := by
  have b : ContinuousLinearMap.adjoint j.toContinuousLinearMap (j x) = x := by
    refine ext_inner_left ℂ fun y => ?_
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact j.inner_map_map y x
  have e : pulled j P x - z • x = ContinuousLinearMap.adjoint j.toContinuousLinearMap (P x - z • j x) := by
    rw [map_sub, map_smul, b]
    rfl
  rw [e]
  exact back_le j _
end pulled

section shown
variable {m K : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

local notation "W" => PiLp 2 (fun _ : Fin m → Fin K => V)

/-- Each joint reading `d` gets the factor `f d`. -/
noncomputable def paint (f : (Fin m → Fin K) → ℂ) : W →ₗ[ℂ] W where
  toFun Ψ := WithLp.toLp 2 fun d => f d • dial Ψ d
  map_add' Ψ Φ := by
    ext d
    show f d • dial (Ψ + Φ) d = f d • dial Ψ d + f d • dial Φ d
    rw [map_add, PiLp.add_apply, smul_add]
  map_smul' z Ψ := by
    ext d
    show f d • dial (z • Ψ) d = z • f d • dial Ψ d
    rw [map_smul, PiLp.smul_apply, smul_comm]

theorem paint_le (K0 : 0 < K) {f : (Fin m → Fin K) → ℂ} {C : ℝ} (C0 : 0 ≤ C) (hf : ∀ d, ‖f d‖ ≤ C) (Ψ : W) : ‖paint f Ψ‖ ≤ C * ‖Ψ‖ := by
  rw [← dial_norm K0 Ψ, ← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  refine Finset.sum_le_sum fun d _ => ?_
  show ‖f d • dial Ψ d‖ ^ 2 ≤ _
  rw [norm_smul, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hf d) 2) (sq_nonneg _)

/-- If the hands are inside `D`, only the factors inside `D` count. -/
theorem paint_hands (K0 : 0 < K) {f : (Fin m → Fin K) → ℂ} {D : Set (Fin m → Fin K)} {ω : ℝ} (ω0 : 0 ≤ ω) (h1 : ∀ d ∈ D, ‖f d‖ ≤ ω) (h2 : ∀ d, ‖f d‖ ≤ 2) {Ψ : W} (Ψ1 : ‖Ψ‖ = 1) : ‖paint f Ψ‖ ≤ ω + 2 * ‖out D Ψ‖ := by
  classical
  have n : ∑ d, ‖dial Ψ d‖ ^ 2 = 1 := by rw [← PiLp.norm_sq_eq_of_L2, dial_norm K0, Ψ1, one_pow]
  have s : ‖paint f Ψ‖ ^ 2 ≤ ω ^ 2 + 4 * ‖out D Ψ‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, out_sq, Finset.sum_filter, Finset.mul_sum, ← mul_one (ω ^ 2), ← n, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun d _ => ?_
    show ‖f d • dial Ψ d‖ ^ 2 ≤ _
    rw [norm_smul, mul_pow]
    by_cases h : d ∈ D
    · rw [if_neg (not_not.mpr h), mul_zero, add_zero]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (h1 d h) 2) (sq_nonneg _)
    · rw [if_pos h]
      have a := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (h2 d) 2) (sq_nonneg ‖dial Ψ d‖)
      nlinarith [mul_nonneg (sq_nonneg ω) (sq_nonneg ‖dial Ψ d‖)]
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (s.trans ?_)
  nlinarith [mul_nonneg ω0 (norm_nonneg (out D Ψ))]

variable [CompleteSpace V]

/-- **The factor `f d` for the joint reading `d`, as an observable of the clocks.** -/
noncomputable def shown (K0 : 0 < K) (f : (Fin m → Fin K) → ℂ) (hf : ∀ d, ‖f d‖ ≤ 1) : W →L[ℂ] W :=
  pulled ⟨dial, dial_norm K0⟩ ((paint f).mkContinuous 1 (paint_le K0 zero_le_one hf))

theorem shown_le (K0 : 0 < K) (f : (Fin m → Fin K) → ℂ) (hf : ∀ d, ‖f d‖ ≤ 1) (Ψ : W) : ‖shown K0 f hf Ψ‖ ≤ ‖Ψ‖ :=
  (pulled_le _ _ _).trans ((paint_le K0 zero_le_one hf Ψ).trans_eq (one_mul _))

/-- Its mean is the mean of the factors with the probabilities of the readings. -/
theorem shown_mean (K0 : 0 < K) (f : (Fin m → Fin K) → ℂ) (hf : ∀ d, ‖f d‖ ≤ 1) (Ψ : W) : ⟪Ψ, shown K0 f hf Ψ⟫_ℂ = ∑ d, ((‖dial Ψ d‖ ^ 2 : ℝ) : ℂ) * f d := by
  have h : ⟪Ψ, shown K0 f hf Ψ⟫_ℂ = ⟪dial Ψ, paint f Ψ⟫_ℂ := pulled_mean _ _ _
  rw [h]
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun d _ => ?_
  show ⟪dial Ψ d, f d • dial Ψ d⟫_ℂ = _
  rw [inner_smul_right, inner_self_eq_norm_sq_to_K, mul_comm]
  norm_cast

/-- It acts like the number `z` if the hands are where the factors are near to `z`. -/
theorem shown_near (K0 : 0 < K) (f : (Fin m → Fin K) → ℂ) (hf : ∀ d, ‖f d‖ ≤ 1) (z : ℂ) (Ψ : W) : ‖shown K0 f hf Ψ - z • Ψ‖ ≤ ‖paint (fun d => f d - z) Ψ‖ := by
  have p : paint (fun d => f d - z) Ψ = paint f Ψ - z • dial Ψ := by
    ext d
    show (f d - z) • dial Ψ d = f d • dial Ψ d - z • dial Ψ d
    rw [sub_smul]
  rw [p]
  exact pulled_near _ _ _ _
/-- The phase that turns `f` times while the moment `a d` that belongs to the reading grows by one. -/
noncomputable def spin (K0 : 0 < K) (a : (Fin m → Fin K) → ℝ) (f : ℝ) : W →L[ℂ] W := shown K0 (fun d => turn (f * a d)) fun _ => (turn_norm _).le

/-- The phase is sharp in a state that is near to one with sharp hands. -/
theorem spin_near (K0 : 0 < K) {a : (Fin m → Fin K) → ℝ} {f t ω e : ℝ} (f0 : 0 ≤ f) (f1 : 2 * Real.pi * f ≤ 1) (ω0 : 0 ≤ ω) {D : Set (Fin m → Fin K)} (hD : ∀ d ∈ D, |a d - t| ≤ ω) {Ψ y : W} (y1 : ‖y‖ = 1) (h1 : ‖Ψ - y‖ ≤ e) (h2 : ‖out D y‖ ≤ e) :
    ‖spin K0 a f Ψ - turn (f * t) • Ψ‖ ≤ ω + 4 * e := by
  have two : ∀ d, ‖turn (f * a d) - turn (f * t)‖ ≤ 2 := fun d => (norm_sub_le _ _).trans (by rw [turn_norm, turn_norm]; norm_num)
  have lin : paint (fun d => turn (f * a d) - turn (f * t)) Ψ = paint (fun d => turn (f * a d) - turn (f * t)) y + paint (fun d => turn (f * a d) - turn (f * t)) (Ψ - y) := by rw [← map_add, add_sub_cancel]
  refine (shown_near K0 _ _ _ _).trans ?_
  rw [lin]
  have p := paint_hands K0 ω0 (D := D) (f := fun d => turn (f * a d) - turn (f * t)) (fun d hd => by
    refine (turn_near _ _).trans ?_
    rw [← mul_sub, abs_mul, abs_of_nonneg f0, ← mul_assoc]
    exact (mul_le_mul f1 (hD d hd) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)) two y1
  have r := paint_le K0 zero_le_two two (Ψ - y)
  exact (norm_add_le _ _).trans (by linarith)

/-- In a history with sharp hands the motion turns the phase of the moment around after the right time. -/
theorem spun (U : Motion W) (K0 : 0 < K) {x : W} {y : ℝ → W} (y1 : ∀ t, ‖y t‖ = 1) {Z e ω ℓ : ℝ} (ω0 : 0 ≤ ω) (ℓ1 : 1 ≤ ℓ) (track : ∀ t ∈ Set.Icc 0 Z, ‖U.go t x - y t‖ ≤ e) {N : ℝ → Set (Fin m → Fin K)} (aim : ∀ t ∈ Set.Icc 0 Z, ‖out (N t) (y t)‖ ≤ e) {a : (Fin m → Fin K) → ℝ} (ha : ∀ t ∈ Set.Icc 0 Z, ∀ d ∈ N t, |a d - t| ≤ ω)
    {n : ℕ} (k : Fin n) {t : ℝ} (t0 : 0 ≤ t) (tZ : t + 4 * n * ℓ ≤ Z) : ‖turns U (spin K0 a ((k + 1) / (8 * n * ℓ))) (4 * n * ℓ / (k + 1)) (U.go t x)‖ ≤ 2 * (ω + 4 * e) := by
  have k0 : (0 : ℝ) < k + 1 := by positivity
  have k1 : (k : ℝ) + 1 ≤ n := by exact_mod_cast k.2
  have N0 : (0 : ℝ) < n := k0.trans_le k1
  have ℓ0 : 0 < ℓ := by linarith
  have S0 : 0 < 4 * n * ℓ := by positivity
  have f0 : 0 ≤ ((k : ℝ) + 1) / (8 * n * ℓ) := by positivity
  have f1 : 2 * Real.pi * (((k : ℝ) + 1) / (8 * n * ℓ)) ≤ 1 := by
    rw [← mul_div_assoc, div_le_one (by positivity)]
    have a1 := mul_le_mul Real.pi_le_four k1 k0.le (by norm_num : (0 : ℝ) ≤ 4)
    have a2 := mul_le_mul_of_nonneg_left ℓ1 N0.le
    linarith
  have s1 : 4 * n * ℓ / (k + 1) ≤ 4 * n * ℓ := div_le_self S0.le (by linarith [(Nat.cast_nonneg (k : ℕ) : (0 : ℝ) ≤ (k : ℕ))])
  have s0 : 0 ≤ 4 * n * ℓ / (k + 1) := by positivity
  have ht : t ∈ Set.Icc 0 Z := ⟨t0, by linarith⟩
  have ht' : 4 * n * ℓ / (k + 1) + t ∈ Set.Icc 0 Z := ⟨add_nonneg s0 t0, by linarith⟩
  refine turns_small U _ (z := turn ((k + 1) / (8 * n * ℓ) * t)) (z' := turn ((k + 1) / (8 * n * ℓ) * (4 * n * ℓ / (k + 1) + t))) ?_ (spin_near K0 f0 f1 ω0 (ha t ht) (y1 t) (track t ht) (aim t ht)) (spin_near K0 f0 f1 ω0 (ha _ ht') (y1 _) (track _ ht') (aim _ ht'))
  have h : ((k : ℝ) + 1) / (8 * n * ℓ) * (4 * n * ℓ / (k + 1)) = 1 / 2 := by field_simp; norm_num
  rw [mul_add, turn_add, h, turn_half]
  ring

theorem spin_mean (U : Motion W) (K0 : 0 < K) {Φ : W} (Φ1 : ‖Φ‖ = 1) {κ : ℝ} (st : Still U κ Φ) (a : (Fin m → Fin K) → ℝ) (f s : ℝ) {ε : ℝ} (h : ‖turns U (spin K0 a f) s Φ‖ ≤ ε) : ‖∑ d, ((‖dial Φ d‖ ^ 2 : ℝ) : ℂ) * turn (f * a d)‖ ≤ ε / 2 + κ * |s| := by
  have b := swing U Φ1 st (spin K0 a f) (shown_le K0 _ _) s h
  rwa [spin, shown_mean] at b

omit [CompleteSpace V] in
open Classical in
theorem chance_stretch {Φ : W} (Φ1 : ‖Φ‖ = 1) {a : (Fin m → Fin K) → ℝ} {ℓ z : ℝ} : chance {d | |a d - z| ≤ ℓ} Φ = ∑ d ∈ Finset.univ.filter (fun d => |a d - z| ≤ ℓ), ‖dial Φ d‖ ^ 2 := by
  rw [chance, Φ1, one_pow, div_one, out_sq]
  refine Finset.sum_congr (Finset.filter_congr fun d _ => ?_) fun _ _ => rfl
  simp only [Set.mem_compl_iff, not_not, Set.mem_setOf_eq]

open Classical in
/-- **In a state in which nothing changes, no moment is special.** The numbers `a d` are the moments that belong to the joint readings `d`. The motion carries the phases of these moments along. Then in the state no stretch of moments of the length `2 * ℓ` has a large probability. -/
theorem impartial (U : Motion W) (K0 : 0 < K) {Φ : W} (Φ1 : ‖Φ‖ = 1) {κ : ℝ} (κ0 : 0 ≤ κ) (st : Still U κ Φ) (a : (Fin m → Fin K) → ℝ) {n : ℕ} (n0 : 0 < n) {ℓ ε : ℝ} (ℓ0 : 0 < ℓ) (ε0 : 0 ≤ ε)
    (h : ∀ k : Fin n, ‖turns U (spin K0 a ((k + 1) / (8 * n * ℓ))) (4 * n * ℓ / (k + 1)) Φ‖ ≤ ε) (z : ℝ) : chance {d | |a d - z| ≤ ℓ} Φ ≤ 4 / n + 4 * (ε / 2 + κ * (4 * n * ℓ)) := by
  have N0 : (0 : ℝ) < n := by exact_mod_cast n0
  have p1 : ∑ d, ‖dial Φ d‖ ^ 2 = 1 := by rw [← PiLp.norm_sq_eq_of_L2, dial_norm K0, Φ1, one_pow]
  have means : ∀ k : ℕ, 0 < k → k < n → ‖∑ d, ((‖dial Φ d‖ ^ 2 : ℝ) : ℂ) * turn (k * (1 / (8 * n * ℓ)) * a d)‖ ≤ ε / 2 + κ * (4 * n * ℓ) := fun k k0 kn => by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have b := spin_mean U K0 Φ1 st a _ _ (h ⟨j, by omega⟩)
    have e : ∀ d, ((j + 1 : ℕ) : ℝ) * (1 / (8 * n * ℓ)) * a d = (j + 1) / (8 * n * ℓ) * a d := fun d => by push_cast; ring
    simp only [e]
    refine b.trans (add_le_add_left (mul_le_mul_of_nonneg_left ?_ κ0) _)
    show |4 * n * ℓ / ((j : ℝ) + 1)| ≤ _
    rw [abs_of_pos (by positivity)]
    exact div_le_self (by positivity) (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])
  rw [chance_stretch Φ1]
  exact stretch (fun d => sq_nonneg _) p1 n0 (by positivity) means (by positivity) (le_of_eq (by field_simp)) z
end shown

#print axioms phase_near
#print axioms turn_near
#print axioms turn_half
#print axioms turn_front
#print axioms stretch
#print axioms swing
#print axioms still_up
#print axioms turns_small
#print axioms flat
#print axioms still_parts
#print axioms back_le
#print axioms pulled_le
#print axioms pulled_mean
#print axioms pulled_near
#print axioms paint_le
#print axioms paint_hands
#print axioms shown_le
#print axioms shown_mean
#print axioms shown_near
#print axioms spin_near
#print axioms spun
#print axioms spin_mean
#print axioms chance_stretch
#print axioms impartial
end Impartial
