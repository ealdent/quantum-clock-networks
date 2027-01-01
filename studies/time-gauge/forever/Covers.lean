import Shares
import Shared

/- What the one time covers: every wave, every quantity of the matter, and all sums and products of
   them. For the matter the time is written out. It is log s / (2k) in the growing part and
   the same with a minus sign in the shrinking part. -/
namespace Covers
open Filter Topology Complex Bracket Comoving Pairs Throng Onward Holding Sums Settles Shares ContinuousLinearMap

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
variable {W : Sky F} {σ : Bool} {A A' : ℝ → F →L[ℂ] F} {c c' : ℝ}

theorem br_star {T Q : F →L[ℂ] F} (sa : star Q = Q) : br (star T) Q = -star (br T Q) := by
  unfold br; rw [star_sub, star_mul, star_mul, sa]; abel

theorem star_le (T : F →L[ℂ] F) : ‖star T‖ = ‖T‖ := star_norm T

/-- **One wave.** -/
theorem wave (h : W.Holds) (σ : Bool) (j : ℕ) : ∃ c, Fits W σ (W.d σ j) c := by
  have p := h.s0; have a0 := h.e0₁; have b0 := h.e0₂
  set q := 2 * (2 * W.e₁ + W.e₂) * (W.e₁ + W.e₂) / W.s₀ with hq
  have q0 : 0 ≤ q := by positivity
  have own : ∀ s, W.s₀ ≤ s → br (W.d σ j s) (W.Q s) = br (W.d σ j s) (W.w σ j s) ∧ br (W.Q s) (br (W.d σ j s) (W.w σ j s)) = br (W.w σ j s) (br (W.d σ j s) (W.w σ j s)) := fun s hs => by
    set m := max (W.count s) (j + 1) with hm
    have mem : j ∈ Finset.range m := Finset.mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_self j) (le_max_right _ _))
    set T := ∑ i ∈ (Finset.range m).erase j, W.w σ i s + ((1 / (W.k * s) ^ 2 : ℝ) : ℂ) • W.H with hT
    have e : W.Q s = W.w σ j s + T := by
      unfold Sky.Q; rw [h.K_is σ hs (le_max_left _ _ : W.count s ≤ m), ← Finset.add_sum_erase _ _ mem, hT, add_assoc]
    have c1 : Commute (W.d σ j s) T := (Commute.sum_right _ _ _ fun i hi =>
      d_wave (d := fun j => W.d σ j s) (δ := fun j => W.δ σ j s) (z := fun j => W.z σ j s) (h.two σ s hs) (Finset.ne_of_mem_erase hi).symm).add_right ((h.matter σ j s hs).symm.smul_right _)
    have c2 : Commute (W.w σ j s) T := (Commute.sum_right _ _ _ fun i hi =>
      wave_wave (d := fun j => W.d σ j s) (δ := fun j => W.δ σ j s) (z := fun j => W.z σ j s) (h.two σ s hs) (Finset.ne_of_mem_erase hi).symm).add_right ((h.H_w σ j hs).1.symm.smul_right _)
    have c3 : Commute T (br (W.d σ j s) (W.w σ j s)) := (c1.symm.mul_right c2.symm).sub_right (c2.symm.mul_right c1.symm)
    constructor
    · rw [e]; unfold br; rw [mul_add, add_mul, c1.eq]; abel
    · rw [e]; generalize br (W.d σ j s) (W.w σ j s) = X at c3 ⊢
      unfold br; rw [mul_add, add_mul, c3.eq]; abel
  have b1 : ∀ s, W.s₀ ≤ s → ‖br (W.d σ j s) (W.w σ j s)‖ ≤ (W.e₁ + W.e₂) / s ^ 2 := fun s hs => by
    refine (br_d_le ((h.two σ s hs).zero j) ((h.two σ s hs).one j) (h.size₁ σ j s hs) (h.size₂ σ j s hs)).trans ?_
    rw [add_div]; exact add_le_add (h.each₁ j s hs) (h.each₂ j s hs)
  refine ⟨1 + (W.e₁ + W.e₂) + q, h.along σ j, fun s hs => (d_le ((h.two σ s hs).one j)).trans (by linarith), fun s hs => ?_, fun s hs => ?_⟩
  · have sp := h.pos hs
    rw [(own s hs).1]
    exact (b1 s hs).trans (div_le_div_of_nonneg_right (by linarith) (by positivity))
  · have sp := h.pos hs
    rw [(own s hs).1, (own s hs).2]
    have b2 : ‖W.w σ j s‖ ≤ (2 * W.e₁ + W.e₂) / s ^ 2 := by
      refine (h.w_le σ j hs).1.trans ?_
      calc _ ≤ 2 * (W.e₁ / s ^ 2) + W.e₂ / s ^ 2 := by linarith [h.each₁ j s hs, h.each₂ j s hs]
        _ = _ := by ring
    calc _ ≤ 2 * ‖W.w σ j s‖ * ‖br (W.d σ j s) (W.w σ j s)‖ := br_le _ _
      _ ≤ 2 * ((2 * W.e₁ + W.e₂) / s ^ 2) * ((W.e₁ + W.e₂) / s ^ 2) := by gcongr; exact b1 s hs
      _ = 2 * (2 * W.e₁ + W.e₂) * (W.e₁ + W.e₂) / s / s ^ 3 := by field_simp
      _ ≤ q / s ^ 3 := by rw [hq]; gcongr
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith) (by positivity)

theorem adjoint (h : W.Holds) (f : Fits W σ A c) : Fits W σ (fun s => star (A s)) c where
  along := Carries.star f.along fun s _ => h.Q_star s
  size s hs := by rw [star_le]; exact f.size s hs
  once s hs := by rw [br_star (h.Q_star s), norm_neg, star_le]; exact f.once s hs
  twice s hs := by
    have e : br (W.Q s) (br (star (A s)) (W.Q s)) = star (br (W.Q s) (br (A s) (W.Q s))) := by
      rw [br_star (h.Q_star s)]; unfold br; simp only [star_sub, star_mul, h.Q_star s]; noncomm_ring
    rw [e, star_le]; exact f.twice s hs

theorem scaled (z : ℂ) (f : Fits W σ A c) : Fits W σ (fun s => z • A s) (‖z‖ * c) where
  along := Carries.smul z f.along
  size s hs := by rw [norm_smul]; exact mul_le_mul_of_nonneg_left (f.size s hs) (norm_nonneg z)
  once s hs := by rw [br_smul, norm_smul, mul_div_assoc]; exact mul_le_mul_of_nonneg_left (f.once s hs) (norm_nonneg z)
  twice s hs := by
    have e : br (W.Q s) (br (z • A s) (W.Q s)) = z • br (W.Q s) (br (A s) (W.Q s)) := by
      rw [br_smul]; unfold br; rw [mul_smul_comm, smul_mul_assoc, smul_sub]
    rw [e, norm_smul, mul_div_assoc]; exact mul_le_mul_of_nonneg_left (f.twice s hs) (norm_nonneg z)

theorem added (f : Fits W σ A c) (g : Fits W σ A' c') : Fits W σ (fun s => A s + A' s) (c + c') where
  along := ⟨fun s hs => ((f.along.rate s hs).add (g.along.rate s hs)).congr_deriv (by rw [← smul_add]; congr 1; unfold br; noncomm_ring)⟩
  size s hs := (norm_add_le _ _).trans (add_le_add (f.size s hs) (g.size s hs))
  once s hs := by
    have e : br (A s + A' s) (W.Q s) = br (A s) (W.Q s) + br (A' s) (W.Q s) := by unfold br; noncomm_ring
    rw [e, add_div]; exact (norm_add_le _ _).trans (add_le_add (f.once s hs) (g.once s hs))
  twice s hs := by
    have e : br (W.Q s) (br (A s + A' s) (W.Q s)) = br (W.Q s) (br (A s) (W.Q s)) + br (W.Q s) (br (A' s) (W.Q s)) := by unfold br; noncomm_ring
    rw [e, add_div]; exact (norm_add_le _ _).trans (add_le_add (f.twice s hs) (g.twice s hs))

theorem product (h : W.Holds) (f : Fits W σ A c) (g : Fits W σ A' c') : Fits W σ (fun s => A s * A' s) (2 * c * c' + 2 * c * c' / W.s₀) where
  along := Carries.mul f.along g.along
  size s hs := by
    have a0 := f.c0; have b0 := g.c0; have p := h.s0
    have : 0 ≤ c * c' := by positivity
    have : 0 ≤ 2 * c * c' / W.s₀ := by positivity
    have := (norm_mul_le (A s) (A' s)).trans (mul_le_mul (f.size s hs) (g.size s hs) (norm_nonneg _) a0)
    linarith
  once s hs := by
    have a0 := f.c0; have b0 := g.c0; have p := h.s0; have sp := h.pos hs
    have e : br (A s * A' s) (W.Q s) = A s * br (A' s) (W.Q s) + br (A s) (W.Q s) * A' s := by unfold br; noncomm_ring
    have : 0 ≤ 2 * c * c' / W.s₀ := by positivity
    have h1 := (norm_mul_le (A s) (br (A' s) (W.Q s))).trans (mul_le_mul (f.size s hs) (g.once s hs) (norm_nonneg _) a0)
    have h2 := (norm_mul_le (br (A s) (W.Q s)) (A' s)).trans (mul_le_mul (f.once s hs) (g.size s hs) (norm_nonneg _) (by positivity))
    rw [e]
    calc _ ≤ c * (c' / s ^ 2) + c / s ^ 2 * c' := (norm_add_le _ _).trans (add_le_add h1 h2)
      _ = (2 * c * c') / s ^ 2 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith) (by positivity)
  twice s hs := by
    have a0 := f.c0; have b0 := g.c0; have p := h.s0; have sp := h.pos hs
    set X := br (A s) (W.Q s) with hX
    set Y := br (A' s) (W.Q s) with hY
    have e : br (W.Q s) (br (A s * A' s) (W.Q s)) = (A s * br (W.Q s) Y + br (W.Q s) X * A' s) - (2 : ℂ) • (X * Y) := by
      rw [hX, hY, two_smul]; unfold br; noncomm_ring
    have h1 := (norm_mul_le (A s) (br (W.Q s) Y)).trans (mul_le_mul (f.size s hs) (g.twice s hs) (norm_nonneg _) a0)
    have h2 := (norm_mul_le (br (W.Q s) X) (A' s)).trans (mul_le_mul (f.twice s hs) (g.size s hs) (norm_nonneg _) (by positivity))
    have h3 := (norm_mul_le X Y).trans (mul_le_mul (f.once s hs) (g.once s hs) (norm_nonneg _) (by positivity))
    have h4 : ‖(2 : ℂ) • (X * Y)‖ ≤ 2 * (c / s ^ 2 * (c' / s ^ 2)) := by rw [norm_smul]; norm_num; exact h3
    rw [e]
    calc _ ≤ c * (c' / s ^ 3) + c / s ^ 3 * c' + 2 * (c / s ^ 2 * (c' / s ^ 2)) := (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2)) h4)
      _ = (2 * c * c' + 2 * c * c' / s) / s ^ 3 := by field_simp; ring
      _ ≤ _ := by gcongr

/-- What the matter does by itself in the time that the size s stands for: the quantity C, turned by
    Schrödinger's equation for the energy H. The time is log s / (2k), with the sign of the part. -/
noncomputable def time (W : Sky F) (σ : Bool) (s : ℝ) : ℝ := sign σ * (Real.log s / (2 * W.k))
noncomputable def turned (W : Sky F) (σ : Bool) (C : F →L[ℂ] F) (s : ℝ) : F →L[ℂ] F := Shared.turn W.H (time W σ s) * C * Shared.turn W.H (-time W σ s)

theorem both_turn {R : Type*} [Ring R] [Algebra ℂ R] {H C U V : R} (cU : Commute H U) (z : ℂ) :
    z • (U * ((-I) • H)) * C * V + U * C * ((-z) • (V * ((-I) • H))) = (I * z) • (U * C * V * H - H * (U * C * V)) := by
  have e : H * (U * C * V) = U * H * C * V := by rw [← mul_assoc, ← mul_assoc, cU.eq]
  have e' : U * C * (V * H) = U * C * V * H := by rw [mul_assoc (U * C)]
  rw [e]
  simp only [mul_smul_comm, smul_mul_assoc, e']
  module

/-- **Every quantity of the matter.** The bound depends on C only through its size. -/
theorem matter (h : W.Holds) {C : F →L[ℂ] F} (cC : ∀ j s, W.s₀ ≤ s → Commute C (W.d σ j s) ∧ Commute C (star (W.d σ j s))) :
    Fits W σ (turned W σ C) (‖C‖ * (1 + 2 * heat W + 4 * heat W ^ 2 / W.s₀)) := by
  have kp := h.k0; have p := h.s0; have η0 := heat0 W
  have sym : (W.H : F →ₗ[ℂ] F).IsSymmetric := fun a b => by
    have h1 := h.self
    calc _ = inner ℂ ((star W.H) a) b := by rw [h1]; rfl
      _ = _ := by rw [star_eq_adjoint, adjoint_inner_left]; rfl
  have one : ∀ t, ‖Shared.turn W.H t‖ ≤ 1 := fun t => opNorm_le_bound _ zero_le_one fun v => by rw [Shared.norm_turn sym, one_mul]
  have tH : ∀ t, Commute W.H (Shared.turn W.H t) := fun t => ((((Commute.refl W.H).smul_right _).smul_right _).exp_right ℂ)
  have sz : ∀ s, ‖turned W σ C s‖ ≤ ‖C‖ := fun s => by
    have h1 := norm_mul_le (Shared.turn W.H (time W σ s) * C) (Shared.turn W.H (-time W σ s))
    have h2 := norm_mul_le (Shared.turn W.H (time W σ s)) C
    calc _ ≤ _ := h1
      _ ≤ (1 * ‖C‖) * 1 := mul_le_mul (h2.trans (mul_le_mul_of_nonneg_right (one _) (norm_nonneg _))) (one _) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  -- it does not notice the waves
  have cK : ∀ s, W.s₀ ≤ s → Commute (turned W σ C s) (W.K s) := fun s hs => by
    have cT : ∀ t j, Commute (Shared.turn W.H t) (W.w σ j s) := fun t j => (((h.H_w σ j hs).1.symm.smul_right _).smul_right _).exp_right ℂ |>.symm
    rw [h.K_is σ hs le_rfl]
    exact Commute.sum_right _ _ _ fun j _ => ((cT _ j).mul_left (with_wave (cC j s hs).1 (cC j s hs).2 _ _)).mul_left (cT _ j)
  have e1 : ∀ s, W.s₀ ≤ s → br (turned W σ C s) (W.Q s) = ((1 / (W.k * s) ^ 2 : ℝ) : ℂ) • br (turned W σ C s) W.H := fun s hs => by
    unfold br Sky.Q; rw [mul_add, add_mul, (cK s hs).eq, mul_smul_comm, smul_mul_assoc, smul_sub]; abel
  have e2 : ∀ s, W.s₀ ≤ s → br (W.Q s) (br (turned W σ C s) (W.Q s)) = (((1 / (W.k * s) ^ 2) ^ 2 : ℝ) : ℂ) • br W.H (br (turned W σ C s) W.H) := fun s hs => by
    have cKH : Commute (W.K s) W.H := by rw [h.K_is σ hs le_rfl]; exact (Commute.sum_right _ _ _ fun j _ => (h.H_w σ j hs).1).symm
    have c1 : Commute (W.K s) (br (turned W σ C s) W.H) := ((cK s hs).symm.mul_right cKH).sub_right (cKH.mul_right (cK s hs).symm)
    rw [e1 s hs]
    generalize br (turned W σ C s) W.H = X at c1 ⊢
    unfold br Sky.Q
    simp only [add_mul, mul_add, mul_smul_comm, smul_mul_assoc, c1.eq]
    push_cast
    module
  have b1 : ∀ s, ‖br (turned W σ C s) W.H‖ ≤ 2 * ‖C‖ * ‖W.H‖ := fun s => (br_le _ _).trans (by gcongr; exact sz s)
  have hh : ‖W.H‖ = heat W * W.k ^ 2 := by unfold heat; field_simp
  have C0 := norm_nonneg C
  have more : 0 ≤ 4 * heat W ^ 2 / W.s₀ := by positivity
  refine ⟨⟨fun s hs => ?_⟩, fun s _ => (sz s).trans (le_mul_of_one_le_right C0 (by linarith)), fun s hs => ?_, fun s hs => ?_⟩
  · have sp := h.pos hs
    have dt : HasDerivAt (time W σ) (sign σ * (s⁻¹ / (2 * W.k))) s := ((Real.hasDerivAt_log sp.ne').div_const _).const_mul _
    have d := (((Shared.turns W.H dt).mul_const C).mul (Shared.turns W.H dt.neg)).hasDerivWithinAt (s := Set.Ici W.s₀)
    refine d.congr_deriv ?_
    have coef : (I * (W.pace σ s : ℝ) / 2) * ((1 / (W.k * s) ^ 2 : ℝ) : ℂ) = I * ((sign σ * (s⁻¹ / (2 * W.k)) : ℝ) : ℂ) := by
      have : (W.k : ℂ) ≠ 0 := by exact_mod_cast kp.ne'
      have : (s : ℂ) ≠ 0 := by exact_mod_cast sp.ne'
      unfold Sky.pace; push_cast; field_simp
    rw [e1 s hs, smul_smul, coef, ofReal_neg]
    exact both_turn (tH _) _
  · have sp := h.pos hs
    rw [e1 s hs, norm_smul, norm_real, Real.norm_of_nonneg (by positivity)]
    calc _ ≤ 1 / (W.k * s) ^ 2 * (2 * ‖C‖ * ‖W.H‖) := by gcongr; exact b1 s
      _ = ‖C‖ * (2 * heat W) / s ^ 2 := by rw [hh]; field_simp
      _ ≤ _ := by gcongr; linarith
  · have sp := h.pos hs
    rw [e2 s hs, norm_smul, norm_real, Real.norm_of_nonneg (by positivity)]
    calc _ ≤ (1 / (W.k * s) ^ 2) ^ 2 * (2 * ‖W.H‖ * (2 * ‖C‖ * ‖W.H‖)) := by
          refine mul_le_mul_of_nonneg_left ((br_le _ _).trans ?_) (by positivity)
          gcongr; exact b1 s
      _ = ‖C‖ * (4 * heat W ^ 2 / s) / s ^ 3 := by rw [hh]; field_simp; ring
      _ ≤ ‖C‖ * (4 * heat W ^ 2 / W.s₀) / s ^ 3 := by gcongr
      _ ≤ _ := by gcongr; linarith

/-- The number 1 is such a quantity, so the size of each part has a limit. -/
theorem size (h : W.Holds) (σ : Bool) : Fits W σ (fun _ => 1) 1 where
  along := ⟨fun s _ => (hasDerivWithinAt_const s (Set.Ici W.s₀) (1 : F →L[ℂ] F)).congr_deriv (by unfold br; simp)⟩
  size _ _ := norm_id_le
  once s hs := by have := h.pos hs
                  have e : br (1 : F →L[ℂ] F) (W.Q s) = 0 := by unfold br; simp
                  rw [e, norm_zero]; positivity
  twice s hs := by have := h.pos hs
                   have e : br (W.Q s) (br (1 : F →L[ℂ] F) (W.Q s)) = 0 := by unfold br; simp
                   rw [e, norm_zero]; positivity

variable {x y : ℝ → F} {s₁ : ℝ}

/-- **The size of the growing part minus that of the shrinking part never changes.** So a part cannot fade away
    if it starts as the larger one. -/
theorem balance (h : W.Holds) (S : Solves W x y s₁) {s : ℝ} (hs : s₁ ≤ s) :
    ‖side x y true s‖ ^ 2 - ‖side x y false s‖ ^ 2 = ‖side x y true s₁‖ ^ 2 - ‖side x y false s₁‖ ^ 2 := by
  have e : ∀ s, ‖side x y true s‖ ^ 2 - ‖side x y false s‖ ^ 2 = -4 * (inner ℂ (x s) (y s)).im := fun s => by
    have n : ∀ v : F, ‖v‖ ^ 2 = (inner ℂ v v).re := fun v => by rw [inner_self_eq_norm_sq_to_K]; norm_cast
    have sy : (inner ℂ (y s) (x s)).im = -(inner ℂ (x s) (y s)).im := by
      have := congrArg im (inner_conj_symm (𝕜 := ℂ) (y s) (x s)); rw [conj_im] at this; linarith
    rw [n, n]; unfold side sign
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, map_mul, conj_I, conj_ofReal, add_re, add_im, mul_re, mul_im, neg_re, neg_im, I_re, I_im, ofReal_re, ofReal_im, sy]
    ring
  have d : ∀ t ∈ Set.Icc s₁ s, HasDerivWithinAt (fun s => inner ℂ (x s) (y s) - inner ℂ (y s) (x s)) 0 (Set.Ici s₁) t := fun t ht => by
    have hx := S.first t ht.1
    have hy := S.second t ht.1
    refine ((hx.inner ℂ hy).sub (hy.inner ℂ hx)).congr_deriv ?_
    have q : inner ℂ (W.Q t (x t)) (x t) = inner ℂ (x t) (W.Q t (x t)) := by
      calc _ = inner ℂ ((star (W.Q t)) (x t)) (x t) := by rw [h.Q_star t]
        _ = _ := by rw [star_eq_adjoint, adjoint_inner_left]
    simp only [inner_neg_right, inner_neg_left, inner_smul_right, inner_smul_left, inner_add_right, inner_add_left, conj_ofReal, q]
    ring
  have c := constant_of_derivWithin_zero (f := fun s => inner ℂ (x s) (y s) - inner ℂ (y s) (x s)) (a := s₁) (b := s)
    (fun t ht => ((d t ht).mono Set.Icc_subset_Ici_self).differentiableWithinAt)
    (fun t ht => ((d t ⟨ht.1, ht.2.le⟩).mono Set.Icc_subset_Ici_self).derivWithin (uniqueDiffOn_Icc (ht.1.trans_lt ht.2) t ⟨ht.1, ht.2.le⟩)) s (Set.right_mem_Icc.mpr hs)
  have im2 : ∀ s, (inner ℂ (x s) (y s) - inner ℂ (y s) (x s)).im = 2 * (inner ℂ (x s) (y s)).im := fun s => by
    have := congrArg im (inner_conj_symm (𝕜 := ℂ) (y s) (x s)); rw [conj_im] at this
    rw [sub_im]; linarith
  have := congrArg im c
  simp only [im2] at this
  rw [e, e]; linarith

#print axioms balance
#print axioms wave
#print axioms product
#print axioms matter
end Covers
