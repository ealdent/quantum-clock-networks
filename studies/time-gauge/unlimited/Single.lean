import Driven

/- **One wave for all later sizes.** From a bound on the energy of all waves on the state follows a bound on how far each wave leaves its quiet state, and one on its own energy there. -/
namespace Single
open Complex Set Fields Budget Hush Realm Follow Driven

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {U : World E} {o M : ℕ} {x y : ℝ → E} {N D : ℝ}

/-- What is known so far, up to arrival M. The number N belongs to the size of the state, and D to the energy of all waves on it. -/
structure Under (U : World E) (o M : ℕ) (x y : ℝ → E) (N D : ℝ) : Prop where
  N0 : 0 ≤ N
  D0 : 0 ≤ D
  size : ∀ n, o ≤ n → ∀ s ∈ U.D n, ‖x s‖ + ‖y s‖ ≤ N * s ^ (1 / 12 : ℝ)
  one : ∀ n, o ≤ n → n < M → ∀ s ∈ U.D n, ‖U.T n s (x s)‖ ≤ D * s ^ (1 / 12 : ℝ) / s
  two : ∀ n, o ≤ n → n < M → ∀ s ∈ U.D n, ‖U.T' n s (x s)‖ ≤ (U.r + 2) * D * s ^ (1 / 12 : ℝ) / s ^ 2

/-- How strongly the whole pushes one wave. -/
noncomputable def push (U : World E) (N D : ℝ) : ℝ := (2 * U.k * U.e + U.r + 2) * D + (U.k * U.e ^ 2 + U.r * U.e) * N / U.S 0
noncomputable def F (U : World E) (x y : ℝ → E) (n i : ℕ) (s : ℝ) : ℝ :=
  U.κ s * (2 * U.ε i s * ‖U.T n s (x s)‖ + U.ε i s ^ 2 * (‖x s‖ + ‖y s‖)) + U.r / s * U.ε i s * (‖x s‖ + ‖y s‖) + ‖U.T' n s (x s)‖

theorem F0 (h : U.Holds) {n i : ℕ} {s : ℝ} (hs : 0 < s) : 0 ≤ F U x y n i s := by
  have := h.ε0 (i := i) hs; have := h.k0; have := h.r0
  unfold F World.κ; positivity

theorem push0 (h : U.Holds) (N0 : 0 ≤ N) (D0 : 0 ≤ D) : 0 ≤ push U N D := by
  have := h.k0; have := h.r0; have := h.e0; have := h.S0
  unfold push; positivity

/-- The size of the energy of wave i at the size at which it comes in, and later. -/
theorem ε_le (h : U.Holds) {i : ℕ} {s : ℝ} (hs : U.S i ≤ s) : s * U.ε i s ≤ U.e / U.S 0 ∧ U.ε i s ≤ U.e * (U.S i ^ 2)⁻¹ := by
  have p := h.pos hs; have Si := h.Sp i; have e0 := h.e0
  have a1 : s ^ (-(1 / 3) : ℝ) ≤ U.S i ^ (-(1 / 3) : ℝ) := Real.rpow_le_rpow_of_nonpos Si hs (by norm_num)
  have a2 : s ^ (-(4 / 3) : ℝ) ≤ U.S i ^ (-(4 / 3) : ℝ) := Real.rpow_le_rpow_of_nonpos Si hs (by norm_num)
  have e1 : s * s ^ (-(4 / 3) : ℝ) = s ^ (-(1 / 3) : ℝ) := by nth_rw 1 [← Real.rpow_one s]; exact rj p (by norm_num)
  have e2 : U.S i ^ (-(2 / 3) : ℝ) * U.S i ^ (-(1 / 3) : ℝ) = (U.S i)⁻¹ := by rw [rj Si (c := -1) (by norm_num), Real.rpow_neg_one]
  have e3 : U.S i ^ (-(2 / 3) : ℝ) * U.S i ^ (-(4 / 3) : ℝ) = (U.S i ^ 2)⁻¹ := by
    rw [rj Si (c := -2) (by norm_num), Real.rpow_neg Si.le]; norm_cast
  unfold World.ε
  constructor
  · calc _ = U.e * (U.S i ^ (-(2 / 3) : ℝ) * (s * s ^ (-(4 / 3) : ℝ))) := by ring
      _ ≤ U.e * (U.S i ^ (-(2 / 3) : ℝ) * U.S i ^ (-(1 / 3) : ℝ)) := by rw [e1]; gcongr
      _ = U.e / U.S i := by rw [e2]; rfl
      _ ≤ _ := by have := h.S0; have := h.S_ge i; gcongr
  · calc _ ≤ U.e * U.S i ^ (-(2 / 3) : ℝ) * U.S i ^ (-(4 / 3) : ℝ) := by gcongr
      _ = _ := by rw [mul_assoc, e3]

theorem F_le (h : U.Holds) (u : Under U o M x y N D) {n i : ℕ} (l : o ≤ n) (lM : n < M) (il : i ≤ n) {s : ℝ} (hs : s ∈ U.D n) :
    s ^ (-(1 / 12) : ℝ) * F U x y n i s ≤ push U N D * U.S i ^ (-(2 / 3) : ℝ) * s ^ (-(1 / 3) - 1 : ℝ) := by
  have li := h.into il hs
  have p := h.pos hs.1; have Si := h.Sp i; have e0 := h.e0; have k0 := h.k0; have r0 := h.r0; have S0 := h.S0
  have N0 := u.N0; have D0 := u.D0
  have s0 : U.S 0 ≤ s := (h.S_ge n).trans hs.1
  have w := h.ε0 (i := i) p
  obtain ⟨w1, -⟩ := ε_le h li
  set t := s ^ (1 / 12 : ℝ) with ht
  have t0 : 0 < t := Real.rpow_pos_of_pos p _
  have e1 : s ^ (-(1 / 12) : ℝ) * t = 1 := by rw [ht, rj p (c := 0) (by norm_num), Real.rpow_zero]
  have q0 := Real.rpow_nonneg p.le (-(1 / 12) : ℝ)
  have b0 := u.size n l s hs
  have b1 := u.one n l lM s hs
  have b2 := u.two n l lM s hs
  have ε' : U.ε i s = U.e * (U.S i ^ (-(2 / 3) : ℝ) * s ^ (-(1 / 3) - 1 : ℝ)) := by unfold World.ε; norm_num; ring
  set Q := U.S i ^ (-(2 / 3) : ℝ) * s ^ (-(1 / 3) - 1 : ℝ) with hQ
  have two : 1 / s ^ 2 ≤ Q := by
    have a1 : s ^ (-(2 / 3) : ℝ) ≤ U.S i ^ (-(2 / 3) : ℝ) := Real.rpow_le_rpow_of_nonpos Si li (by norm_num)
    have e2 : s ^ (-(2 / 3) : ℝ) * s ^ (-(1 / 3) - 1 : ℝ) = 1 / s ^ 2 := by
      rw [rj p (c := -2) (by norm_num), Real.rpow_neg p.le, one_div]; norm_cast
    rw [← e2, hQ]; gcongr
  have Q0 : 0 ≤ Q := by positivity
  have low : F U x y n i s ≤ t * ((2 * U.k * U.e) * D * Q + U.k * U.e * (s * U.ε i s) * N * Q + U.r * U.e * N * Q / s + (U.r + 2) * D * (1 / s ^ 2)) := by
    unfold F World.κ
    calc _ ≤ U.k * s * (2 * U.ε i s * (D * t / s) + U.ε i s ^ 2 * (N * t)) + U.r / s * U.ε i s * (N * t) + (U.r + 2) * D * t / s ^ 2 := by gcongr
      _ = t * ((2 * U.k * U.ε i s) * D + U.k * U.ε i s * (s * U.ε i s) * N + U.r * U.ε i s * N / s + (U.r + 2) * D * (1 / s ^ 2)) := by field_simp
      _ = _ := by nth_rw 1 [ε']; nth_rw 1 [ε']; nth_rw 2 [ε']; ring
  calc _ ≤ s ^ (-(1 / 12) : ℝ) * (t * ((2 * U.k * U.e) * D * Q + U.k * U.e * (s * U.ε i s) * N * Q + U.r * U.e * N * Q / s + (U.r + 2) * D * (1 / s ^ 2))) := by gcongr
    _ = (2 * U.k * U.e) * D * Q + U.k * U.e * (s * U.ε i s) * N * Q + U.r * U.e * N * Q / s + (U.r + 2) * D * (1 / s ^ 2) := by rw [← mul_assoc, e1, one_mul]
    _ ≤ (2 * U.k * U.e) * D * Q + U.k * U.e * (U.e / U.S 0) * N * Q + U.r * U.e * N * Q / U.S 0 + (U.r + 2) * D * Q := by gcongr
    _ = push U N D * Q := by unfold push; ring
    _ = _ := by rw [hQ]; ring

theorem gaps (h : U.Holds) {n i : ℕ} (il : i ≤ n) {s : ℝ} (hs : s ∈ U.D n) :
    ‖gap U.κ (U.T n) (U.T' n) (ls U i) (ms U i) x y s‖ ≤ F U x y n i s ∧ ‖U.W i s (gap U.κ (U.T n) (U.T' n) (ls U i) (ms U i) x y s)‖ ≤ U.ε i s * F U x y n i s := by
  have li := h.into il hs
  have p := h.pos hs.1
  have w := h.ε0 (i := i) p
  have κ0 : 0 ≤ U.κ s := mul_nonneg h.k0.le p.le
  obtain ⟨c1, -, c2, c3⟩ := h.others il hs
  have a := h.quiet true i s li
  have b := h.quiet false i s li
  constructor
  · have g := gap_le (O := 1) (x := x) (y := y) (s := s) (l := ls U i) (m := ms U i) rfl rfl κ0 zero_le_one w (h.symK i s li) (h.symK' i s li) a.plain b.plain a.plain b.plain a.asks b.asks c1 (c2 true) (c2 false) (c3 true) (c3 false)
    rw [one_mul] at g; exact g
  · exact gap_le (O := U.W i s) (x := x) (y := y) (s := s) (l := ls U i) (m := ms U i) rfl rfl κ0 w w (h.symK i s li) (h.symK' i s li) a.heavy b.heavy a.plain b.plain a.asks b.asks c1 (c2 true) (c2 false) (c3 true) (c3 false)

theorem ms_le (h : U.Holds) {i : ℕ} {s : ℝ} (li : U.S i ≤ s) : Bd (ms U i s) 1 ∧ Bd (U.W i s * ms U i s) (U.ε i s) := by
  have nI : ‖(I / 2 : ℂ)‖ = 1 / 2 := by simp
  have a := h.quiet true i s li
  have b := h.quiet false i s li
  constructor
  · unfold ms Hush.em; exact ((a.asks.le.smul _).sub (b.asks.le.smul _)).mono (by rw [nI]; norm_num)
  · have e : U.W i s * ms U i s = (I / 2 : ℂ) • (U.W i s * U.p true i s) - (I / 2 : ℂ) • (U.W i s * U.p false i s) := by unfold ms Hush.em; simp only [mul_sub, mul_smul_comm]
    rw [e]; exact ((a.heavy.zero.smul _).sub (b.heavy.zero.smul _)).mono (by rw [nI]; ring_nf; exact le_rfl)

/-- What comes in with wave j, on a state in which wave j is quiet. -/
theorem kick (h : U.Holds) {j : ℕ} {u : E} (q : U.door j u = u) : ‖U.K j (U.S j) u‖ ≤ U.e * (U.S j ^ 2)⁻¹ * ‖u‖ ∧ ‖U.W j (U.S j) (U.K j (U.S j) u)‖ ≤ U.e ^ 2 * (U.S j ^ 2)⁻¹ ^ 2 * ‖u‖ := by
  have a := h.quiet true j _ le_rfl
  have w := h.ε0 (i := j) (h.Sp j)
  have l := (ε_le h (le_refl (U.S j))).2
  have e0 := h.e0; have Sj := h.Sp j
  have w' : 0 ≤ U.e * (U.S j ^ 2)⁻¹ := by positivity
  have k1 := a.plain.one u
  have k2 := a.heavy.one u
  simp only [one_mul, Module.End.mul_apply] at k1 k2
  change ‖U.K j (U.S j) (U.door j u)‖ ≤ _ at k1
  change ‖U.W j (U.S j) (U.K j (U.S j) (U.door j u))‖ ≤ _ at k2
  rw [q] at k1 k2
  refine ⟨k1.trans (by gcongr), k2.trans ?_⟩
  calc _ ≤ (U.e * (U.S j ^ 2)⁻¹) * (U.e * (U.S j ^ 2)⁻¹) * ‖u‖ := by gcongr
    _ = _ := by ring

/-- The two energies of wave i. -/
noncomputable def Φ (U : World E) (x y : ℝ → E) (i n : ℕ) (s : ℝ) : ℝ := energy (U.T n) (X (ls U i) (ms U i) x y) (Y (U.T n) (ls U i) (ms U i) x y) s
noncomputable def Ψ (U : World E) (x y : ℝ → E) (i n : ℕ) (s : ℝ) : ℝ := energy (U.T n) (fun s => U.W i s (X (ls U i) (ms U i) x y s)) (fun s => U.W i s (Y (U.T n) (ls U i) (ms U i) x y s)) s

/-- **How far wave i leaves its quiet state.** -/
theorem first (h : U.Holds) (R : U.Run o x y) (u : Under U o M x y N D) {i n₀ : ℕ} (l₀ : o ≤ n₀) (i₀ : i ≤ n₀) {a : ℝ} (a0 : 0 ≤ a)
    (start : U.S n₀ ^ (-(1 / 6) : ℝ) * Φ U x y i n₀ (U.S n₀) + (U.e * N) ^ 2 * room U i n₀ ≤ (a / U.S i) ^ 2) {n : ℕ} (l : n₀ ≤ n) (lM : n < M) {s : ℝ} (hs : s ∈ U.D n) :
    Real.sqrt (Φ U x y i n s) ≤ (a + 3 * push U N D) / U.S i * s ^ (1 / 12 : ℝ) := by
  have Si := h.Sp i; have S₀ := h.Sp n₀
  have P0 := push0 h u.N0 u.D0
  have g0 := h.mono i₀
  have key := chain (U := U) (Φ := Φ U x y i) (P := fun n => F U x y n i) (J := fun n => (U.e * N) ^ 2 * room U i n) (μ := -(1 / 12)) (c := a / U.S i) (C := push U N D * U.S i ^ (-(2 / 3) : ℝ)) (q := 1 / 3) (n₀ := n₀) (M := M) h (by norm_num) (by positivity) (by positivity)
    (fun n => mul_nonneg (sq_nonneg _) (room_le h i n).1)
    (fun n l _ s hs => energy_rate (fun t ht => h.symT ht) (h.mT n) (pair h R (l₀.trans l) (i₀.trans l)).1 hs)
    (fun n l _ s hs => by
      have p := h.pos hs.1
      have il := i₀.trans l
      obtain ⟨f0, f1, -, -⟩ := h.size hs (X (ls U i) (ms U i) x y) (Y (U.T n) (ls U i) (ms U i) x y)
      have g := (gaps (x := x) (y := y) h il hs).1
      have t1 := (h.forms hs (X (ls U i) (ms U i) x y s)).2
      have t2 : (inner ℂ (Y (U.T n) (ls U i) (ms U i) x y s) (gap U.κ (U.T n) (U.T' n) (ls U i) (ms U i) x y s)).re ≤ Real.sqrt (Φ U x y i n s) * F U x y n i s :=
        (re_le_norm _).trans ((norm_inner_le_norm _ _).trans (mul_le_mul f1 g (norm_nonneg _) (Real.sqrt_nonneg _)))
      have e : Φ U x y i n s = ‖Y (U.T n) (ls U i) (ms U i) x y s‖ ^ 2 + U.heat n s (X (ls U i) (ms U i) x y s) := rfl
      have t3 : 1 / 6 / s * U.heat n s (X (ls U i) (ms U i) x y s) ≤ 1 / 6 / s * Φ U x y i n s := by rw [e]; gcongr; exact le_add_of_nonneg_left (sq_nonneg _)
      simp only [inner_zero_right, zero_re, mul_zero, add_zero]
      calc _ ≤ 1 / 6 / s * Φ U x y i n s + 2 * (Real.sqrt (Φ U x y i n s) * F U x y n i s) := by linarith
        _ = _ := by ring)
    (fun n l lM s hs => F_le h u (l₀.trans l) lM (i₀.trans l) hs)
    (fun n l _ => by
      have on := l₀.trans l
      obtain ⟨d1, -⟩ := at_door h n
      have j : Φ U x y i (n + 1) (U.S (n + 1)) = Φ U x y i n (U.S (n + 1)) + ‖(1 * ms U i (U.S (n + 1))) (U.K (n + 1) (U.S (n + 1)) (x (U.S (n + 1))))‖ ^ 2 := jump h R on (i₀.trans l) (B := fun _ => 1) (Commute.one_left _)
      have p := h.Sp (n + 1)
      have k1 := (ms_le h (h.mono (show i ≤ n + 1 by omega))).1 (U.K (n + 1) (U.S (n + 1)) (x (U.S (n + 1))))
      have k2 := (kick h (still h R on (n + 1) (Nat.lt_succ_self n) _ d1).1).1
      have k3 : ‖x (U.S (n + 1))‖ ≤ N * U.S (n + 1) ^ (1 / 12 : ℝ) := (le_add_of_nonneg_right (norm_nonneg _)).trans (u.size n on _ d1)
      have e0 := h.e0; have N0 := u.N0
      have r := (room_le h i n).2.2 (i₀.trans l)
      have e1 : U.S (n + 1) ^ (-(1 / 6) : ℝ) * (U.S (n + 1) ^ (1 / 12 : ℝ)) ^ 2 = 1 := by rw [sq, rj p rfl, rj p (c := 0) (by norm_num), Real.rpow_zero]
      have w := Real.rpow_nonneg p.le (-(1 / 6) : ℝ)
      rw [show (2 * -(1 / 12) : ℝ) = -(1 / 6) by norm_num, j]
      have big : ‖(1 * ms U i (U.S (n + 1))) (U.K (n + 1) (U.S (n + 1)) (x (U.S (n + 1))))‖ ≤ U.e * (U.S (n + 1) ^ 2)⁻¹ * (N * U.S (n + 1) ^ (1 / 12 : ℝ)) := by
        rw [one_mul]; rw [one_mul] at k1; exact k1.trans (k2.trans (by gcongr))
      have sqb := pow_le_pow_left₀ (norm_nonneg _) big 2
      calc _ ≤ U.S (n + 1) ^ (-(1 / 6) : ℝ) * (Φ U x y i n (U.S (n + 1)) + (U.e * (U.S (n + 1) ^ 2)⁻¹ * (N * U.S (n + 1) ^ (1 / 12 : ℝ))) ^ 2) + (U.e * N) ^ 2 * room U i (n + 1) := by gcongr
        _ = U.S (n + 1) ^ (-(1 / 6) : ℝ) * Φ U x y i n (U.S (n + 1)) + (U.e * N) ^ 2 * ((U.S (n + 1) ^ 2)⁻¹ ^ 2 * (U.S (n + 1) ^ (-(1 / 6) : ℝ) * (U.S (n + 1) ^ (1 / 12 : ℝ)) ^ 2) + room U i (n + 1)) := by ring
        _ ≤ _ := by rw [e1, mul_one]; exact add_le_add le_rfl (mul_le_mul_of_nonneg_left r (sq_nonneg _)))
    (by rw [show (2 * -(1 / 12) : ℝ) = -(1 / 6) by norm_num]; exact start) n l lM s hs
  rw [neg_neg] at key
  have a1 : U.S n₀ ^ (-(1 / 3) : ℝ) ≤ U.S i ^ (-(1 / 3) : ℝ) := Real.rpow_le_rpow_of_nonpos Si g0 (by norm_num)
  have e2 : U.S i ^ (-(2 / 3) : ℝ) * U.S i ^ (-(1 / 3) : ℝ) = (U.S i)⁻¹ := by rw [rj Si (c := -1) (by norm_num), Real.rpow_neg_one]
  have p := h.pos hs.1
  refine key.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg p.le _))
  calc _ ≤ a / U.S i + push U N D * U.S i ^ (-(2 / 3) : ℝ) / (1 / 3) * U.S i ^ (-(1 / 3) : ℝ) := by gcongr
    _ = a / U.S i + 3 * push U N D * (U.S i ^ (-(2 / 3) : ℝ) * U.S i ^ (-(1 / 3) : ℝ)) := by ring
    _ = _ := by rw [e2]; ring

#print axioms F_le
#print axioms gaps
#print axioms kick
#print axioms first
end Single
