import Single

/- The energy of one wave on the part of the state that has left its quiet state. It may be large, but the expansion thins it out, and this wins. -/
namespace Heavier
open Complex Set Fields Budget Hush Realm Follow Driven Single

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {U : World E} {o M : ℕ} {x y : ℝ → E} {N D : ℝ}

/-- How fast the energy of wave i on its companions changes. -/
theorem thins (h : U.Holds) {n i : ℕ} (il : i ≤ n) {s : ℝ} (hs : s ∈ U.D n) {X₀ Y₀ g : E} {f : ℝ} (hg : ‖U.W i s g‖ ≤ U.ε i s * f) {Φ₀ Ψ₀ : ℝ} (eΦ : Φ₀ = ‖Y₀‖ ^ 2 + U.heat n s X₀) (eΨ : Ψ₀ = ‖U.W i s Y₀‖ ^ 2 + U.heat n s (U.W i s X₀)) :
    (inner ℂ (U.W i s X₀) (U.T' n s (U.W i s X₀))).re + 2 * (inner ℂ (U.W i s X₀ + U.T n s (U.W i s X₀)) (U.W' i s X₀)).re + 2 * (inner ℂ (U.W i s Y₀) (U.W i s g + U.W' i s Y₀)).re ≤
      -(2 * (13 / 12) / s) * Ψ₀ + 2 * Real.sqrt Ψ₀ * (U.ε i s * (U.c / s * Real.sqrt Φ₀ + f)) := by
  have li := h.into il hs
  have p := h.pos hs.1; have c0 := h.c0
  have w := h.ε0 (i := i) p
  have t1 := (h.forms hs (U.W i s X₀)).2
  have t2 := h.damp n i il s hs X₀
  have t4 := h.damp₁ i s li Y₀
  have A1 := h.heat0 hs (U.W i s X₀)
  have A2 := h.heat0 hs X₀
  set a := U.heat n s (U.W i s X₀) with ha
  set b := U.heat n s X₀ with hb
  set c := ‖U.W i s Y₀‖ with hc
  set d := ‖Y₀‖ with hd
  have c1 : 0 ≤ c := norm_nonneg _
  have d1 : 0 ≤ d := norm_nonneg _
  have Ψ0 : 0 ≤ Ψ₀ := by rw [eΨ]; positivity
  have Φ0 : 0 ≤ Φ₀ := by rw [eΦ]; positivity
  have cΨ : c ≤ Real.sqrt Ψ₀ := Real.le_sqrt_of_sq_le (by rw [eΨ]; linarith)
  have t3 : (inner ℂ (U.W i s Y₀) (U.W i s g)).re ≤ Real.sqrt Ψ₀ * (U.ε i s * f) :=
    (re_le_norm _).trans ((norm_inner_le_norm _ _).trans (mul_le_mul cΨ hg (norm_nonneg _) (Real.sqrt_nonneg _)))
  have CS : Real.sqrt a * Real.sqrt b + c * d ≤ Real.sqrt Ψ₀ * Real.sqrt Φ₀ := by
    rw [← Real.sqrt_mul Ψ0]
    refine Real.le_sqrt_of_sq_le ?_
    have qa := Real.sq_sqrt A1
    have qb := Real.sq_sqrt A2
    rw [eΨ, eΦ]
    nlinarith [sq_nonneg (Real.sqrt a * d - c * Real.sqrt b)]
  have CS' := mul_le_mul_of_nonneg_left CS (show 0 ≤ U.c / s * U.ε i s by positivity)
  have slack : 0 ≤ 1 / s * (1 / 3 * a + 1 / 2 * c ^ 2) := by positivity
  rw [inner_add_right, add_re]
  calc _ ≤ 1 / 6 / s * a + 2 * (-(4 / 3 / s) * a + U.c / s * U.ε i s * (Real.sqrt a * Real.sqrt b)) + 2 * (Real.sqrt Ψ₀ * (U.ε i s * f) + (-(4 / 3 / s) * c ^ 2 + U.c / s * U.ε i s * (c * d))) := by linarith
    _ = -(2 * (13 / 12) / s) * (c ^ 2 + a) - 1 / s * (1 / 3 * a + 1 / 2 * c ^ 2) + 2 * (U.c / s * U.ε i s * (Real.sqrt a * Real.sqrt b + c * d)) + 2 * (Real.sqrt Ψ₀ * (U.ε i s * f)) := by ring
    _ ≤ -(2 * (13 / 12) / s) * (c ^ 2 + a) + 2 * (U.c / s * U.ε i s * (Real.sqrt Ψ₀ * Real.sqrt Φ₀)) + 2 * (Real.sqrt Ψ₀ * (U.ε i s * f)) := by linarith
    _ = _ := by rw [← eΨ]; ring

/-- **The energy of wave i away from its quiet state.** -/
theorem second (h : U.Holds) (R : U.Run o x y) (u : Under U o M x y N D) {i n₀ : ℕ} (l₀ : o ≤ n₀) (i₀ : i ≤ n₀) {A b : ℝ} (A0 : 0 ≤ A) (b0 : 0 ≤ b)
    (known : ∀ n, n₀ ≤ n → n < M → ∀ s ∈ U.D n, Real.sqrt (Φ U x y i n s) ≤ A / U.S i * s ^ (1 / 12 : ℝ))
    (start : U.S n₀ ^ (13 / 6 : ℝ) * Ψ U x y i n₀ (U.S n₀) + (U.e ^ 2 * N) ^ 2 * U.S i ^ (-(5 / 3) : ℝ) * room U i n₀ ≤ (b * U.S i ^ (-(11 / 6) : ℝ)) ^ 2) {n : ℕ} (l : n₀ ≤ n) (lM : n < M) {s : ℝ} (hs : s ∈ U.D n) :
    Real.sqrt (Ψ U x y i n s) ≤ (b + 6 * U.e * (U.c * A + push U N D)) * U.S i ^ (-(11 / 6) : ℝ) * s ^ (-(13 / 12) : ℝ) := by
  have Si := h.Sp i; have S₀ := h.Sp n₀; have e0 := h.e0; have c0 := h.c0
  have P0 := push0 h u.N0 u.D0
  have g0 := h.mono i₀
  have key := chain (U := U) (Φ := Ψ U x y i) (P := fun n s => U.ε i s * (U.c / s * Real.sqrt (Φ U x y i n s) + F U x y n i s)) (J := fun n => (U.e ^ 2 * N) ^ 2 * U.S i ^ (-(5 / 3) : ℝ) * room U i n) (μ := 13 / 12)
    (c := b * U.S i ^ (-(11 / 6) : ℝ)) (C := U.e * (U.c * A + push U N D) * U.S i ^ (-(5 / 3) : ℝ)) (q := 1 / 6) (n₀ := n₀) (M := M) h (by norm_num) (by positivity) (by positivity)
    (fun n => mul_nonneg (by positivity) (room_le h i n).1)
    (fun n l _ s hs => energy_rate (fun t ht => h.symT ht) (h.mT n) (pair h R (l₀.trans l) (i₀.trans l)).2 hs)
    (fun n l _ s hs => thins h (i₀.trans l) hs (gaps (x := x) (y := y) h (i₀.trans l) hs).2 rfl rfl)
    (fun n l lM s hs => by
      have p := h.pos hs.1
      have li := h.into (i₀.trans l) hs
      have k := known n l lM s hs
      have g := F_le h u (l₀.trans l) lM (i₀.trans l) hs
      have w := h.ε0 (i := i) p
      have t0 := Real.rpow_pos_of_pos p (1 / 12 : ℝ)
      have g' : F U x y n i s ≤ s ^ (1 / 12 : ℝ) * (push U N D * U.S i ^ (-(2 / 3) : ℝ) * s ^ (-(1 / 3) - 1 : ℝ)) := by
        have e1 : s ^ (1 / 12 : ℝ) * s ^ (-(1 / 12) : ℝ) = 1 := by rw [rj p (c := 0) (by norm_num), Real.rpow_zero]
        calc _ = s ^ (1 / 12 : ℝ) * (s ^ (-(1 / 12) : ℝ) * F U x y n i s) := by rw [← mul_assoc, e1, one_mul]
          _ ≤ _ := by gcongr
      have e1 : s ^ (13 / 12 : ℝ) * s ^ (-(4 / 3) : ℝ) * s⁻¹ * s ^ (1 / 12 : ℝ) = s ^ (-(1 / 6) - 1 : ℝ) := by
        rw [← Real.rpow_neg_one, rj p rfl, rj p rfl, rj p rfl]; norm_num
      have e2 : s ^ (13 / 12 : ℝ) * s ^ (-(4 / 3) : ℝ) * s ^ (1 / 12 : ℝ) * s ^ (-(1 / 3) - 1 : ℝ) = s ^ (-(1 / 3) : ℝ) * s ^ (-(1 / 6) - 1 : ℝ) := by
        rw [rj p rfl, rj p rfl, rj p rfl, rj p rfl]; norm_num
      have e3 : U.S i ^ (-(2 / 3) : ℝ) * (U.S i)⁻¹ = U.S i ^ (-(5 / 3) : ℝ) := by rw [← Real.rpow_neg_one, rj Si rfl]; norm_num
      have e4 : U.S i ^ (-(2 / 3) : ℝ) * U.S i ^ (-(2 / 3) : ℝ) * U.S i ^ (-(1 / 3) : ℝ) = U.S i ^ (-(5 / 3) : ℝ) := by rw [rj Si rfl, rj Si rfl]; norm_num
      have a1 : s ^ (-(1 / 3) : ℝ) ≤ U.S i ^ (-(1 / 3) : ℝ) := Real.rpow_le_rpow_of_nonpos Si li (by norm_num)
      have z0 := Real.rpow_pos_of_pos p (-(1 / 6) - 1 : ℝ)
      beta_reduce
      calc _ ≤ s ^ (13 / 12 : ℝ) * (U.ε i s * (U.c / s * (A / U.S i * s ^ (1 / 12 : ℝ)) + s ^ (1 / 12 : ℝ) * (push U N D * U.S i ^ (-(2 / 3) : ℝ) * s ^ (-(1 / 3) - 1 : ℝ)))) := by gcongr
        _ = U.e * U.c * A * (U.S i ^ (-(2 / 3) : ℝ) * (U.S i)⁻¹) * (s ^ (13 / 12 : ℝ) * s ^ (-(4 / 3) : ℝ) * s⁻¹ * s ^ (1 / 12 : ℝ)) +
            U.e * push U N D * (U.S i ^ (-(2 / 3) : ℝ) * U.S i ^ (-(2 / 3) : ℝ)) * (s ^ (13 / 12 : ℝ) * s ^ (-(4 / 3) : ℝ) * s ^ (1 / 12 : ℝ) * s ^ (-(1 / 3) - 1 : ℝ)) := by unfold World.ε; ring
        _ = U.e * U.c * A * U.S i ^ (-(5 / 3) : ℝ) * s ^ (-(1 / 6) - 1 : ℝ) + U.e * push U N D * (U.S i ^ (-(2 / 3) : ℝ) * U.S i ^ (-(2 / 3) : ℝ) * s ^ (-(1 / 3) : ℝ)) * s ^ (-(1 / 6) - 1 : ℝ) := by rw [e1, e2, e3]; ring
        _ ≤ U.e * U.c * A * U.S i ^ (-(5 / 3) : ℝ) * s ^ (-(1 / 6) - 1 : ℝ) + U.e * push U N D * (U.S i ^ (-(2 / 3) : ℝ) * U.S i ^ (-(2 / 3) : ℝ) * U.S i ^ (-(1 / 3) : ℝ)) * s ^ (-(1 / 6) - 1 : ℝ) := by gcongr
        _ = _ := by rw [e4]; ring)
    (fun n l _ => by
      have on := l₀.trans l
      obtain ⟨d1, -⟩ := at_door h n
      have li : U.S i ≤ U.S (n + 1) := h.mono (show i ≤ n + 1 by omega)
      have j : Ψ U x y i (n + 1) (U.S (n + 1)) = Ψ U x y i n (U.S (n + 1)) + ‖(U.W i (U.S (n + 1)) * ms U i (U.S (n + 1))) (U.K (n + 1) (U.S (n + 1)) (x (U.S (n + 1))))‖ ^ 2 := jump h R on (i₀.trans l) (B := U.W i) (apart h (i₀.trans l)).2.2.2.2.1
      have p := h.Sp (n + 1)
      have w := h.ε0 (i := i) p
      have k1 := (ms_le h li).2 (U.K (n + 1) (U.S (n + 1)) (x (U.S (n + 1))))
      have k2 := (kick h (still h R on (n + 1) (Nat.lt_succ_self n) _ d1).1).1
      have k3 : ‖x (U.S (n + 1))‖ ≤ N * U.S (n + 1) ^ (1 / 12 : ℝ) := (le_add_of_nonneg_right (norm_nonneg _)).trans (u.size n on _ d1)
      have N0 := u.N0
      have r := (room_le h i n).2.2 (i₀.trans l)
      have big : ‖(U.W i (U.S (n + 1)) * ms U i (U.S (n + 1))) (U.K (n + 1) (U.S (n + 1)) (x (U.S (n + 1))))‖ ≤ U.ε i (U.S (n + 1)) * (U.e * (U.S (n + 1) ^ 2)⁻¹ * (N * U.S (n + 1) ^ (1 / 12 : ℝ))) :=
        k1.trans (mul_le_mul_of_nonneg_left (k2.trans (by gcongr)) w)
      have sqb := pow_le_pow_left₀ (norm_nonneg _) big 2
      have e1 : U.S (n + 1) ^ (13 / 6 : ℝ) * (U.S (n + 1) ^ (-(4 / 3) : ℝ) * U.S (n + 1) ^ (-(4 / 3) : ℝ)) * (U.S (n + 1) ^ (1 / 12 : ℝ) * U.S (n + 1) ^ (1 / 12 : ℝ)) = U.S (n + 1) ^ (-(1 / 3) : ℝ) := by
        rw [rj p rfl, rj p rfl, rj p rfl, rj p rfl]; norm_num
      have e4 : U.S i ^ (-(2 / 3) : ℝ) * U.S i ^ (-(2 / 3) : ℝ) * U.S i ^ (-(1 / 3) : ℝ) = U.S i ^ (-(5 / 3) : ℝ) := by rw [rj Si rfl, rj Si rfl]; norm_num
      have a1 : U.S (n + 1) ^ (-(1 / 3) : ℝ) ≤ U.S i ^ (-(1 / 3) : ℝ) := Real.rpow_le_rpow_of_nonpos Si li (by norm_num)
      have z := Real.rpow_nonneg p.le (13 / 6 : ℝ)
      rw [show (2 * (13 / 12) : ℝ) = 13 / 6 by norm_num, j]
      calc _ ≤ U.S (n + 1) ^ (13 / 6 : ℝ) * (Ψ U x y i n (U.S (n + 1)) + (U.ε i (U.S (n + 1)) * (U.e * (U.S (n + 1) ^ 2)⁻¹ * (N * U.S (n + 1) ^ (1 / 12 : ℝ)))) ^ 2) + (U.e ^ 2 * N) ^ 2 * U.S i ^ (-(5 / 3) : ℝ) * room U i (n + 1) := by gcongr
        _ = U.S (n + 1) ^ (13 / 6 : ℝ) * Ψ U x y i n (U.S (n + 1)) + (U.e ^ 2 * N) ^ 2 * (U.S i ^ (-(2 / 3) : ℝ) * U.S i ^ (-(2 / 3) : ℝ) *
              (U.S (n + 1) ^ (13 / 6 : ℝ) * (U.S (n + 1) ^ (-(4 / 3) : ℝ) * U.S (n + 1) ^ (-(4 / 3) : ℝ)) * (U.S (n + 1) ^ (1 / 12 : ℝ) * U.S (n + 1) ^ (1 / 12 : ℝ)))) * (U.S (n + 1) ^ 2)⁻¹ ^ 2 + (U.e ^ 2 * N) ^ 2 * U.S i ^ (-(5 / 3) : ℝ) * room U i (n + 1) := by
            unfold World.ε; ring
        _ ≤ U.S (n + 1) ^ (13 / 6 : ℝ) * Ψ U x y i n (U.S (n + 1)) + (U.e ^ 2 * N) ^ 2 * (U.S i ^ (-(2 / 3) : ℝ) * U.S i ^ (-(2 / 3) : ℝ) * U.S i ^ (-(1 / 3) : ℝ)) * (U.S (n + 1) ^ 2)⁻¹ ^ 2 + (U.e ^ 2 * N) ^ 2 * U.S i ^ (-(5 / 3) : ℝ) * room U i (n + 1) := by
            rw [e1]; gcongr
        _ = U.S (n + 1) ^ (13 / 6 : ℝ) * Ψ U x y i n (U.S (n + 1)) + (U.e ^ 2 * N) ^ 2 * U.S i ^ (-(5 / 3) : ℝ) * ((U.S (n + 1) ^ 2)⁻¹ ^ 2 + room U i (n + 1)) := by rw [e4]; ring
        _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left r (by positivity)))
    (by rw [show (2 * (13 / 12) : ℝ) = 13 / 6 by norm_num]; exact start) n l lM s hs
  have a1 : U.S n₀ ^ (-(1 / 6) : ℝ) ≤ U.S i ^ (-(1 / 6) : ℝ) := Real.rpow_le_rpow_of_nonpos Si g0 (by norm_num)
  have e2 : U.S i ^ (-(5 / 3) : ℝ) * U.S i ^ (-(1 / 6) : ℝ) = U.S i ^ (-(11 / 6) : ℝ) := by rw [rj Si rfl]; norm_num
  have p := h.pos hs.1
  refine key.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg p.le _))
  calc _ ≤ b * U.S i ^ (-(11 / 6) : ℝ) + U.e * (U.c * A + push U N D) * U.S i ^ (-(5 / 3) : ℝ) / (1 / 6) * U.S i ^ (-(1 / 6) : ℝ) := by gcongr
    _ = b * U.S i ^ (-(11 / 6) : ℝ) + 6 * U.e * (U.c * A + push U N D) * (U.S i ^ (-(5 / 3) : ℝ) * U.S i ^ (-(1 / 6) : ℝ)) := by ring
    _ = _ := by rw [e2]; ring

/-- What a wave brings along when it comes in quietly. -/
theorem arrive (h : U.Holds) (R : U.Run o x y) (N0 : 0 ≤ N) (size : ∀ n, o ≤ n → ∀ s ∈ U.D n, ‖x s‖ + ‖y s‖ ≤ N * s ^ (1 / 12 : ℝ)) {j : ℕ} (oj : o ≤ j) :
    U.S (j + 1) ^ (-(1 / 6) : ℝ) * Φ U x y (j + 1) (j + 1) (U.S (j + 1)) ≤ (U.e * N / U.S 0 / U.S (j + 1)) ^ 2 ∧
      U.S (j + 1) ^ (13 / 6 : ℝ) * Ψ U x y (j + 1) (j + 1) (U.S (j + 1)) ≤ (U.e ^ 2 * N / U.S 0 * U.S (j + 1) ^ (-(11 / 6) : ℝ)) ^ 2 := by
  have e0 := h.e0; have S0 := h.S0; have Si := h.Sp (j + 1)
  obtain ⟨d1, -⟩ := at_door h j
  obtain ⟨qx, qy⟩ := still h R oj (j + 1) (Nat.lt_succ_self j) _ d1
  obtain ⟨eX, eY⟩ := enters h qx qy
  obtain ⟨k1, k2⟩ := kick h qy
  have ny : ‖y (U.S (j + 1))‖ ≤ N * U.S (j + 1) ^ (1 / 12 : ℝ) := (le_add_of_nonneg_left (norm_nonneg _)).trans (size j oj _ d1)
  have n2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  have S01 := h.S_ge (j + 1)
  have eΦ : Φ U x y (j + 1) (j + 1) (U.S (j + 1)) = ‖(1 / 2 : ℂ) • U.K (j + 1) (U.S (j + 1)) (y (U.S (j + 1)))‖ ^ 2 := by
    unfold Φ energy; rw [eX, eY, norm_neg]; simp
  have eΨ : Ψ U x y (j + 1) (j + 1) (U.S (j + 1)) = ‖(1 / 2 : ℂ) • U.W (j + 1) (U.S (j + 1)) (U.K (j + 1) (U.S (j + 1)) (y (U.S (j + 1))))‖ ^ 2 := by
    unfold Ψ energy; beta_reduce; rw [eX, eY, map_neg, map_smul, norm_neg]; simp
  rw [eΦ, eΨ, norm_smul, norm_smul, n2]
  clear eΦ eΨ eX eY d1 qx qy
  have w20 := norm_nonneg (U.W (j + 1) (U.S (j + 1)) (U.K (j + 1) (U.S (j + 1)) (y (U.S (j + 1)))))
  generalize ‖U.W (j + 1) (U.S (j + 1)) (U.K (j + 1) (U.S (j + 1)) (y (U.S (j + 1))))‖ = w₂ at *
  have w10 := norm_nonneg (U.K (j + 1) (U.S (j + 1)) (y (U.S (j + 1))))
  generalize ‖U.K (j + 1) (U.S (j + 1)) (y (U.S (j + 1)))‖ = w₁ at *
  have ny0 := norm_nonneg (y (U.S (j + 1)))
  generalize ‖y (U.S (j + 1))‖ = z at *
  generalize U.S (j + 1) = s at *
  have t0 := Real.rpow_nonneg Si.le (1 / 12 : ℝ)
  have i1 : (s ^ 2)⁻¹ ≤ 1 / U.S 0 / s := by rw [div_div, ← one_div]; exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have w1 := Real.rpow_nonneg Si.le (-(1 / 6) : ℝ)
  have w2 := Real.rpow_nonneg Si.le (13 / 6 : ℝ)
  have l1 : w₁ ≤ U.e * (s ^ 2)⁻¹ * (N * s ^ (1 / 12 : ℝ)) := k1.trans (by gcongr)
  have l2 : w₂ ≤ U.e ^ 2 * (s ^ 2)⁻¹ ^ 2 * (N * s ^ (1 / 12 : ℝ)) := k2.trans (by gcongr)
  constructor
  · have e1 : s ^ (-(1 / 6) : ℝ) * (s ^ (1 / 12 : ℝ)) ^ 2 = 1 := by rw [sq, rj Si rfl, rj Si (c := 0) (by norm_num), Real.rpow_zero]
    calc _ ≤ s ^ (-(1 / 6) : ℝ) * (U.e * (s ^ 2)⁻¹ * (N * s ^ (1 / 12 : ℝ))) ^ 2 := by
          refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) 2) w1
      _ = (U.e * N * (s ^ 2)⁻¹) ^ 2 * (s ^ (-(1 / 6) : ℝ) * (s ^ (1 / 12 : ℝ)) ^ 2) := by ring
      _ ≤ (U.e * N * (1 / U.S 0 / s)) ^ 2 := by rw [e1, mul_one]; gcongr
      _ = _ := by ring
  · have e1 : s ^ (13 / 6 : ℝ) * (s ^ (1 / 12 : ℝ)) ^ 2 * (s ^ 2)⁻¹ * (s ^ 2)⁻¹ = (s ^ (-(5 / 6) : ℝ)) ^ 2 := by
      rw [sq (s ^ (1 / 12 : ℝ)), ← Real.rpow_natCast s 2, ← Real.rpow_neg Si.le, rj Si rfl, rj Si rfl, rj Si rfl, rj Si rfl, ← Real.rpow_natCast, ← Real.rpow_mul Si.le]; norm_num
    have e2 : s ^ (-(5 / 6) : ℝ) * s⁻¹ = s ^ (-(11 / 6) : ℝ) := by rw [← Real.rpow_neg_one, rj Si rfl]; norm_num
    have hw : 0 ≤ U.e ^ 2 * (s ^ 2)⁻¹ ^ 2 * (N * s ^ (1 / 12 : ℝ)) := by positivity
    have sqb : (1 / 2 * w₂) ^ 2 ≤ (U.e ^ 2 * (s ^ 2)⁻¹ ^ 2 * (N * s ^ (1 / 12 : ℝ))) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    calc _ ≤ s ^ (13 / 6 : ℝ) * (U.e ^ 2 * (s ^ 2)⁻¹ ^ 2 * (N * s ^ (1 / 12 : ℝ))) ^ 2 := mul_le_mul_of_nonneg_left sqb w2
      _ = (U.e ^ 2 * N * (s ^ 2)⁻¹) ^ 2 * (s ^ (13 / 6 : ℝ) * (s ^ (1 / 12 : ℝ)) ^ 2 * (s ^ 2)⁻¹ * (s ^ 2)⁻¹) := by ring
      _ ≤ (U.e ^ 2 * N * (1 / U.S 0 / s)) ^ 2 * (s ^ (-(5 / 6) : ℝ)) ^ 2 := by rw [e1]; gcongr
      _ = (U.e ^ 2 * N / U.S 0 * (s ^ (-(5 / 6) : ℝ) * s⁻¹)) ^ 2 := by ring
      _ = _ := by rw [e2]

/-- **The start.** The first waves may be in any state, and each later wave comes in quietly. One pair of numbers serves for all waves. -/
theorem starts (h : U.Holds) (R : U.Run o x y) (N0 : 0 ≤ N) (size : ∀ n, o ≤ n → ∀ s ∈ U.D n, ‖x s‖ + ‖y s‖ ≤ N * s ^ (1 / 12 : ℝ)) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ ∀ i, U.S (max i o) ^ (-(1 / 6) : ℝ) * Φ U x y i (max i o) (U.S (max i o)) + (U.e * N) ^ 2 * room U i (max i o) ≤ (a / U.S i) ^ 2 ∧
      U.S (max i o) ^ (13 / 6 : ℝ) * Ψ U x y i (max i o) (U.S (max i o)) + (U.e ^ 2 * N) ^ 2 * U.S i ^ (-(5 / 3) : ℝ) * room U i (max i o) ≤ (b * U.S i ^ (-(11 / 6) : ℝ)) ^ 2 := by
  have e0 := h.e0; have ν0 := h.ν0; have S0 := h.S0
  have oD : ∀ n, U.S n ∈ U.D n := fun n => ⟨le_rfl, h.mono (Nat.le_succ n)⟩
  have Φ0 : ∀ i n, 0 ≤ Φ U x y i n (U.S n) := fun i n => (h.size (oD n) _ _).1
  have Ψ0 : ∀ i n, 0 ≤ Ψ U x y i n (U.S n) := fun i n => (h.size (oD n) _ _).1
  set a₁ := ∑ i ∈ Finset.range (o + 1), U.S i ^ 2 * (U.S o ^ (-(1 / 6) : ℝ) * Φ U x y i o (U.S o)) with ha₁
  set b₁ := ∑ i ∈ Finset.range (o + 1), (U.S i ^ (-(11 / 6) : ℝ))⁻¹ ^ 2 * (U.S o ^ (13 / 6 : ℝ) * Ψ U x y i o (U.S o)) with hb₁
  have pa : ∀ i, 0 ≤ U.S i ^ 2 * (U.S o ^ (-(1 / 6) : ℝ) * Φ U x y i o (U.S o)) := fun i => mul_nonneg (sq_nonneg _) (mul_nonneg (Real.rpow_nonneg (h.Sp o).le _) (Φ0 i o))
  have pb : ∀ i, 0 ≤ (U.S i ^ (-(11 / 6) : ℝ))⁻¹ ^ 2 * (U.S o ^ (13 / 6 : ℝ) * Ψ U x y i o (U.S o)) := fun i => mul_nonneg (sq_nonneg _) (mul_nonneg (Real.rpow_nonneg (h.Sp o).le _) (Ψ0 i o))
  have a₁0 : 0 ≤ a₁ := Finset.sum_nonneg fun i _ => pa i
  have b₁0 : 0 ≤ b₁ := Finset.sum_nonneg fun i _ => pb i
  have qν := Real.sq_sqrt ν0.le
  have ν1 := Real.sqrt_nonneg U.ν
  refine ⟨Real.sqrt a₁ + U.e * N / U.S 0 + 2 * Real.sqrt U.ν * (U.e * N), Real.sqrt b₁ + U.e ^ 2 * N / U.S 0 + 2 * Real.sqrt U.ν * (U.e ^ 2 * N), by positivity, by positivity, fun i => ?_⟩
  have Si := h.Sp i
  have r := (room_le h i (max i o)).2.1
  -- the room for the jumps
  have g1 : (U.e * N) ^ 2 * room U i (max i o) ≤ (2 * Real.sqrt U.ν * (U.e * N) / U.S i) ^ 2 := by
    calc _ ≤ (U.e * N) ^ 2 * (4 * U.ν / U.S i ^ 2) := by gcongr
      _ = Real.sqrt U.ν ^ 2 * (4 * (U.e * N) ^ 2 / U.S i ^ 2) := by rw [qν]; ring
      _ = _ := by ring
  have e5 : U.S i ^ (-(5 / 3) : ℝ) * (U.S i ^ 2)⁻¹ = (U.S i ^ (-(11 / 6) : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast (U.S i) 2, ← Real.rpow_neg Si.le, rj Si rfl, ← Real.rpow_natCast, ← Real.rpow_mul Si.le]; norm_num
  have g2 : (U.e ^ 2 * N) ^ 2 * U.S i ^ (-(5 / 3) : ℝ) * room U i (max i o) ≤ (2 * Real.sqrt U.ν * (U.e ^ 2 * N) * U.S i ^ (-(11 / 6) : ℝ)) ^ 2 := by
    calc _ ≤ (U.e ^ 2 * N) ^ 2 * U.S i ^ (-(5 / 3) : ℝ) * (4 * U.ν / U.S i ^ 2) := by gcongr
      _ = (U.e ^ 2 * N) ^ 2 * (4 * U.ν) * (U.S i ^ (-(5 / 3) : ℝ) * (U.S i ^ 2)⁻¹) := by ring
      _ = Real.sqrt U.ν ^ 2 * (4 * (U.e ^ 2 * N) ^ 2 * (U.S i ^ (-(11 / 6) : ℝ)) ^ 2) := by rw [e5, qν]; ring
      _ = _ := by ring
  have z : 0 < U.S i ^ (-(11 / 6) : ℝ) := Real.rpow_pos_of_pos Si _
  -- the two starting values
  have st : U.S (max i o) ^ (-(1 / 6) : ℝ) * Φ U x y i (max i o) (U.S (max i o)) ≤ ((Real.sqrt a₁ + U.e * N / U.S 0) / U.S i) ^ 2 ∧
      U.S (max i o) ^ (13 / 6 : ℝ) * Ψ U x y i (max i o) (U.S (max i o)) ≤ ((Real.sqrt b₁ + U.e ^ 2 * N / U.S 0) * U.S i ^ (-(11 / 6) : ℝ)) ^ 2 := by
    rcases le_or_gt i o with io | io
    · rw [max_eq_right io]
      have m : i ∈ Finset.range (o + 1) := Finset.mem_range.mpr (by omega)
      have k1 := Finset.single_le_sum (fun i _ => pa i) m
      have k2 := Finset.single_le_sum (fun i _ => pb i) m
      rw [← ha₁, ← Real.sq_sqrt a₁0] at k1
      rw [← hb₁, ← Real.sq_sqrt b₁0] at k2
      constructor
      · rw [div_pow, le_div_iff₀ (by positivity), mul_comm]
        refine k1.trans (pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_add_of_nonneg_right (by positivity)) 2)
      · rw [mul_pow]
        have : U.S o ^ (13 / 6 : ℝ) * Ψ U x y i o (U.S o) = (U.S i ^ (-(11 / 6) : ℝ))⁻¹ ^ 2 * (U.S o ^ (13 / 6 : ℝ) * Ψ U x y i o (U.S o)) * (U.S i ^ (-(11 / 6) : ℝ)) ^ 2 := by field_simp
        rw [this]
        exact mul_le_mul_of_nonneg_right (k2.trans (pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_add_of_nonneg_right (by positivity)) 2)) (sq_nonneg _)
    · rw [max_eq_left io.le]
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      obtain ⟨k1, k2⟩ := arrive h R N0 size (show o ≤ j by omega)
      have q1 : 0 ≤ U.e * N / U.S 0 := by positivity
      have q2 : 0 ≤ U.e ^ 2 * N / U.S 0 := by positivity
      exact ⟨k1.trans (pow_le_pow_left₀ (div_nonneg q1 Si.le) (div_le_div_of_nonneg_right (le_add_of_nonneg_left (Real.sqrt_nonneg _)) Si.le) 2),
        k2.trans (pow_le_pow_left₀ (mul_nonneg q2 z.le) (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (Real.sqrt_nonneg _)) z.le) 2)⟩
  constructor
  · refine (add_le_add st.1 g1).trans ?_
    have t1 : 0 ≤ (Real.sqrt a₁ + U.e * N / U.S 0) / U.S i := by positivity
    have t2 : 0 ≤ 2 * Real.sqrt U.ν * (U.e * N) / U.S i := by positivity
    rw [add_div (Real.sqrt a₁ + U.e * N / U.S 0)]; nlinarith
  · refine (add_le_add st.2 g2).trans ?_
    have t1 : 0 ≤ (Real.sqrt b₁ + U.e ^ 2 * N / U.S 0) * U.S i ^ (-(11 / 6) : ℝ) := by positivity
    have t2 : 0 ≤ 2 * Real.sqrt U.ν * (U.e ^ 2 * N) * U.S i ^ (-(11 / 6) : ℝ) := by positivity
    rw [add_mul (Real.sqrt b₁ + U.e ^ 2 * N / U.S 0)]; nlinarith

/-- **Each wave by itself.** The numbers a and b belong to the start and to the size of the state. D is the energy of all waves on the state. -/
theorem each (h : U.Holds) (R : U.Run o x y) (N0 : 0 ≤ N) (size : ∀ n, o ≤ n → ∀ s ∈ U.D n, ‖x s‖ + ‖y s‖ ≤ N * s ^ (1 / 12 : ℝ)) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ ∀ M D, Under U o M x y N D → ∀ n i, o ≤ n → n < M → i ≤ n → ∀ s ∈ U.D n,
      ‖X (ls U i) (ms U i) x y s‖ + ‖Y (U.T n) (ls U i) (ms U i) x y s‖ ≤ 2 * (a + 3 * push U N D) / U.S i * s ^ (1 / 12 : ℝ) ∧
        ‖U.W i s (X (ls U i) (ms U i) x y s)‖ ≤ 2 * (b + 6 * U.e * (U.c * (a + 3 * push U N D) + push U N D)) * U.S i ^ (-(11 / 6) : ℝ) * s ^ (-(13 / 12) : ℝ) := by
  obtain ⟨a, b, a0, b0, st⟩ := starts h R N0 size
  refine ⟨a, b, a0, b0, fun M D u n i on lM il s hs => ?_⟩
  have P0 := push0 h u.N0 u.D0
  have m1 := le_max_left i o
  have m2 := le_max_right i o
  have m3 := max_le il on
  have f1 := fun n l lM s hs => first (n := n) (s := s) h R u m2 m1 a0 (st i).1 l lM hs
  have f2 := second h R u m2 m1 (by positivity : 0 ≤ a + 3 * push U N D) b0 f1 (st i).2 m3 lM hs
  have g1 := (h.size hs (X (ls U i) (ms U i) x y) (Y (U.T n) (ls U i) (ms U i) x y)).2.2.2
  have g2 := (h.size hs (fun s => U.W i s (X (ls U i) (ms U i) x y s)) (fun s => U.W i s (Y (U.T n) (ls U i) (ms U i) x y s))).2.2.1
  constructor
  · calc _ ≤ _ := g1
      _ ≤ 2 * ((a + 3 * push U N D) / U.S i * s ^ (1 / 12 : ℝ)) := by gcongr; exact f1 n m3 lM s hs
      _ = _ := by ring
  · calc _ ≤ _ := g2
      _ ≤ 2 * ((b + 6 * U.e * (U.c * (a + 3 * push U N D) + push U N D)) * U.S i ^ (-(11 / 6) : ℝ) * s ^ (-(13 / 12) : ℝ)) := by gcongr; exact f2
      _ = _ := by ring

#print axioms thins
#print axioms second
#print axioms arrive
#print axioms starts
#print axioms each
end Heavier
