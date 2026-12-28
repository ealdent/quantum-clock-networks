import Relic

/- **The time of the matter.** The main theorem speaks about everything that Schrödinger's equation carries along. This file shows that the quantities of the matter are among them, each moved by the energy H of
   the matter alone. H need not have an upper limit. -/
namespace Readout
open Complex Set Fields Hush Realm Unlimited

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- A quantity A of the matter. It moves by Schrödinger's equation with the energy H of the matter and the time log s/(2k), and it leaves the waves alone. The numbers a, c and d measure A and what does not commute with H. -/
structure Matter (U : World E) (σ : Bool) (A : ℝ → Op E) (a c d : ℝ) : Prop where
  moves : ∀ n, Moves (U.V n) (U.D n) A (fun s => (-(World.sg σ) * I * (U.κ s / 2) * U.b s : ℂ) • (U.H * A s - A s * U.H))
  waves : ∀ i s, U.S i ≤ s → Commute (U.K i s) (A s)
  waves' : ∀ i s, U.S i ≤ s → Commute (U.K' i s) (A s)
  doors : ∀ i s, U.S 0 ≤ s → Commute (A s) (U.door i)
  size : ∀ s, U.S 0 ≤ s → Bd (A s) a
  once : ∀ s, U.S 0 ≤ s → Bd (U.H * A s - A s * U.H) c
  twice : ∀ s, U.S 0 ≤ s → Bd (U.H * (U.H * A s - A s * U.H) - (U.H * A s - A s * U.H) * U.H) d

variable {U : World E} {σ : Bool} {A : ℝ → Op E} {a c d : ℝ}

/-- Only the energy of the matter moves its quantities. The energy of all waves drops out. -/
theorem alone (h : U.Holds) (M : Matter U σ A a c d) {n : ℕ} {s : ℝ} (hs : s ∈ U.D n) : U.T n s * A s - A s * U.T n s = (U.b s : ℂ) • (U.H * A s - A s * U.H) ∧ U.T' n s * A s - A s * U.T' n s = (U.b' s : ℂ) • (U.H * A s - A s * U.H) := by
  have g : ∀ i ∈ Finset.range (n + 1), U.S i ≤ s := fun i hi => h.into (by have := Finset.mem_range.mp hi; omega) hs
  have e1 : Commute (∑ i ∈ Finset.range (n + 1), U.K i s) (A s) := Commute.sum_left _ _ _ fun i hi => M.waves i s (g i hi)
  have e2 : Commute (∑ i ∈ Finset.range (n + 1), U.K' i s) (A s) := Commute.sum_left _ _ _ fun i hi => M.waves' i s (g i hi)
  unfold World.T World.T'
  rw [add_mul, mul_add, add_mul, mul_add, e1.eq, e2.eq]
  simp only [smul_mul_assoc, mul_smul_comm, smul_sub]
  constructor <;> abel

/-- **Every quantity of the matter is carried along**, with the error of the main theorem. -/
theorem carried (h : U.Holds) (a0 : 0 ≤ a) (c0 : 0 ≤ c) (d0 : 0 ≤ d) (M : Matter U σ A a c d) : Notices U σ A (a + c + d) (2 / U.k ^ 2 * U.S 0 ^ (-(2 / 3) : ℝ) + 1 / U.k ^ 4 * U.S 0 ^ (-(5 / 3) : ℝ)) 0 := by
  have k0 := h.k0; have S0 := h.S0
  set γ := 2 / U.k ^ 2 * U.S 0 ^ (-(2 / 3) : ℝ) + 1 / U.k ^ 4 * U.S 0 ^ (-(5 / 3) : ℝ) with hγ
  have z1 := Real.rpow_nonneg S0.le (-(2 / 3) : ℝ)
  have z2 := Real.rpow_nonneg S0.le (-(5 / 3) : ℝ)
  have γ0 : 0 ≤ γ := by positivity
  have low : ∀ {n s}, s ∈ U.D n → U.S 0 ≤ s ∧ 0 < s := fun hs => ⟨(h.S_ge _).trans hs.1, h.pos hs.1⟩
  -- how fast the powers fall
  have w1 : ∀ s, U.S 0 ≤ s → U.b s ≤ 1 / U.k ^ 2 * U.S 0 ^ (-(2 / 3) : ℝ) * s ^ (-(4 / 3) : ℝ) := fun s hs => by
    have p := S0.trans_le hs
    have e : U.b s = 1 / U.k ^ 2 * (s ^ (-(2 / 3) : ℝ) * s ^ (-(4 / 3) : ℝ)) := by
      rw [rj p (c := -2) (by norm_num), Real.rpow_neg p.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; unfold World.b; field_simp
    rw [e, mul_assoc]
    have := Real.rpow_le_rpow_of_nonpos S0 hs (by norm_num : (-(2 / 3) : ℝ) ≤ 0)
    gcongr
  have w2 : ∀ s, U.S 0 ≤ s → U.b s ^ 2 ≤ 1 / U.k ^ 4 * U.S 0 ^ (-(5 / 3) : ℝ) * s ^ (-(4 / 3) : ℝ) / s := fun s hs => by
    have p := S0.trans_le hs
    have e : U.b s ^ 2 = 1 / U.k ^ 4 * (s ^ (-(5 / 3) : ℝ) * s ^ (-(4 / 3) : ℝ)) / s := by
      rw [rj p (c := -3) (by norm_num), Real.rpow_neg p.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; unfold World.b; field_simp
    rw [e, mul_assoc]
    have := Real.rpow_le_rpow_of_nonpos S0 hs (by norm_num : (-(5 / 3) : ℝ) ≤ 0)
    gcongr
  have b0 : ∀ s, 0 ≤ U.b s := fun s => by unfold World.b; positivity
  have t0 : ∀ s, U.S 0 ≤ s → 0 ≤ s ^ (-(4 / 3) : ℝ) := fun s hs => Real.rpow_nonneg (S0.le.trans hs) _
  have γ1 : 2 * (1 / U.k ^ 2 * U.S 0 ^ (-(2 / 3) : ℝ)) ≤ γ := by
    have : 0 ≤ 1 / U.k ^ 4 * U.S 0 ^ (-(5 / 3) : ℝ) := by positivity
    rw [hγ]; linarith [show 2 / U.k ^ 2 * U.S 0 ^ (-(2 / 3) : ℝ) = 2 * (1 / U.k ^ 2 * U.S 0 ^ (-(2 / 3) : ℝ)) by ring]
  have γ2 : 1 / U.k ^ 4 * U.S 0 ^ (-(5 / 3) : ℝ) ≤ γ := by rw [hγ]; exact le_add_of_nonneg_left (by positivity)
  have γ3 : 1 / U.k ^ 2 * U.S 0 ^ (-(2 / 3) : ℝ) ≤ γ := by
    have : 0 ≤ 1 / U.k ^ 2 * U.S 0 ^ (-(2 / 3) : ℝ) := by positivity
    linarith
  have nb : ∀ s, ‖(U.b s : ℂ)‖ = U.b s := fun s => by rw [norm_real, Real.norm_of_nonneg (b0 s)]
  refine ⟨by positivity, γ0, fun n _ => (M.moves n).congr fun s hs => ?_, fun n _ s hs => (M.size s (low hs).1).mono (by linarith), fun n _ s hs => ?_, fun n _ s hs => ?_, fun n _ s hs => ?_, fun n _ => ?_⟩
  · rw [(alone h M hs).1, smul_smul]
  · obtain ⟨l, p⟩ := low hs
    have z := t0 s l
    rw [(alone h M hs).1]
    refine ((M.once s l).smul _).mono ?_
    rw [nb]
    calc _ ≤ γ * s ^ (-(4 / 3) : ℝ) * (a + c + d) := by
          gcongr
          · exact (w1 s l).trans (by gcongr)
          · linarith
      _ = _ := by ring
  · obtain ⟨l, p⟩ := low hs
    have z := t0 s l
    have e : U.T n s * (U.T n s * A s - A s * U.T n s) - (U.T n s * A s - A s * U.T n s) * U.T n s = ((U.b s ^ 2 : ℝ) : ℂ) • (U.H * (U.H * A s - A s * U.H) - (U.H * A s - A s * U.H) * U.H) := by
      have cW : Commute (∑ i ∈ Finset.range (n + 1), U.K i s) (U.H * A s - A s * U.H) := Commute.sum_left _ _ _ fun i hi => by
        have hi' : U.S i ≤ s := h.into (by have := Finset.mem_range.mp hi; omega) hs
        have h1 := M.waves i s hi'; have h2 := (h.HK i s hi').symm
        exact (h2.mul_right h1).sub_right (h1.mul_right h2)
      rw [(alone h M hs).1, mul_smul_comm, smul_mul_assoc, ← smul_sub]
      have : U.T n s * (U.H * A s - A s * U.H) - (U.H * A s - A s * U.H) * U.T n s = (U.b s : ℂ) • (U.H * (U.H * A s - A s * U.H) - (U.H * A s - A s * U.H) * U.H) := by
        unfold World.T; rw [add_mul, mul_add, cW.eq]; simp only [smul_mul_assoc, mul_smul_comm, smul_sub]; abel
      rw [this, smul_smul]; push_cast; rw [sq]
    rw [e]
    refine ((M.twice s l).smul _).mono ?_
    rw [norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    calc _ ≤ γ * s ^ (-(4 / 3) : ℝ) / s * (a + c + d) := by
          gcongr
          · exact (w2 s l).trans (by gcongr)
          · linarith
      _ = _ := by ring
  · obtain ⟨l, p⟩ := low hs
    have z := t0 s l
    rw [(alone h M hs).2]
    refine ((M.once s l).smul _).mono ?_
    have e : ‖(U.b' s : ℂ)‖ = 2 / s * U.b s := by unfold World.b'; rw [norm_real, Real.norm_eq_abs, neg_mul, abs_neg, abs_of_nonneg (mul_nonneg (by positivity) (b0 s))]
    rw [e]
    calc _ ≤ 2 / s * (1 / U.k ^ 2 * U.S 0 ^ (-(2 / 3) : ℝ) * s ^ (-(4 / 3) : ℝ)) * (a + c + d) := by
          gcongr
          · exact w1 s l
          · linarith
      _ = 2 * (1 / U.k ^ 2 * U.S 0 ^ (-(2 / 3) : ℝ)) * (s ^ (-(4 / 3) : ℝ) / s * (a + c + d)) := by ring
      _ ≤ γ * (s ^ (-(4 / 3) : ℝ) / s * (a + c + d)) := by gcongr
      _ = _ := by ring
  · exact ⟨(M.waves _ _ le_rfl).symm, M.doors _ _ (h.S_ge _)⟩

/-- **One time for the matter, for ever.** With real gravitational waves that can hold any number of quanta and that never stop coming in, the mean of each quantity of the matter, turned back by its own
    Schrödinger equation, has a limit in every solution. One number Λ gives the error for all quantities and all later sizes. -/
theorem time {G : Gravitons.Waves E} (H : G.Holds) (weak : 6 * G.e * G.ν * (612 * (12 * G.k * G.e + 10) + 3 / 2) < 1) {o : ℕ} {x y : ℝ → E} (R : G.world.Run o x y) :
    ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ σ A a c d, 0 ≤ a → 0 ≤ c → 0 ≤ d → Matter G.world σ A a c d → ∃ L : ℂ, ∀ n, o ≤ n → ∀ s ∈ Icc (G.S n) (G.S (n + 1)),
      ‖inner ℂ (Circle.side x y σ s) (A s (Circle.side x y σ s)) - L‖ ≤ Λ * (a + c + d) * ((2 / G.k ^ 2 * G.S 0 ^ (-(2 / 3) : ℝ) + 1 / G.k ^ 4 * G.S 0 ^ (-(5 / 3) : ℝ)) * s ^ (-(1 / 4) : ℝ) + s ^ (-(11 / 12) : ℝ)) := by
  obtain ⟨Λ, Λ0, -, -, f⟩ := Relic.lasts H weak R
  refine ⟨Λ, Λ0, fun σ A a c d a0 c0 d0 M => ?_⟩
  obtain ⟨L, l⟩ := f σ A _ _ 0 (carried (Relic.holds H) a0 c0 d0 M)
  exact ⟨L, fun n hn s hs => l n hn (Nat.zero_le n) s hs⟩

/-- **The larger part of the state cannot fade away.** The growing and the shrinking part of the state keep the difference of their sizes for ever, so the limits above are not limits of an empty state. -/
theorem balance (h : U.Holds) {o : ℕ} {x y : ℝ → E} (R : U.Run o x y) (n : ℕ) (l : o ≤ n) {s : ℝ} (hs : s ∈ U.D n) :
    ‖Circle.side x y true s‖ ^ 2 - ‖Circle.side x y false s‖ ^ 2 = ‖Circle.side x y true (U.S o)‖ ^ 2 - ‖Circle.side x y false (U.S o)‖ ^ 2 := by
  have e : ∀ t, ‖Circle.side x y true t‖ ^ 2 - ‖Circle.side x y false t‖ ^ 2 = -4 * (inner ℂ (x t) (y t)).im := fun t => by
    unfold Circle.side World.sg
    simp only [if_true, Bool.false_eq_true, if_false, one_mul, neg_mul, neg_smul, ← sub_eq_add_neg]
    rw [@norm_add_sq ℂ, @norm_sub_sq ℂ, inner_smul_right]
    change _ + 2 * (I * _).re + _ - (_ - 2 * (I * _).re + _) = _
    rw [mul_re, I_re, I_im]; ring
  have step : ∀ n, o ≤ n → ∀ t ∈ U.D n, (inner ℂ (x t) (y t)).im = (inner ℂ (x (U.S n)) (y (U.S n))).im := fun n l t ht => by
    have S := R.solves n l
    have d : ∀ t ∈ U.D n, HasDerivWithinAt (fun t => (inner ℂ (x t) (y t)).im) 0 (U.D n) t := fun t ht => by
      have k := imCLM.hasFDerivAt.comp_hasDerivWithinAt t ((S.first t ht).inner ℂ (S.second t ht))
      refine k.congr_deriv ?_
      have r : (inner ℂ (x t) (U.T n t (x t))).im = 0 := conj_eq_iff_im.mp (by rw [inner_conj_symm]; exact h.symT ht _ _)
      have r1 : ∀ v : E, (inner ℂ v v).im = 0 := fun v => by rw [inner_self_eq_norm_sq_to_K]; norm_cast
      simp only [imCLM_apply, inner_neg_right, inner_smul_right, inner_smul_left, inner_add_right, conj_ofReal, add_im, neg_im, im_ofReal_mul, r, r1]; ring
    exact constant_of_has_deriv_right_zero (fun u hu => (d u hu).continuousWithinAt) (fun u hu => (d u ⟨hu.1, hu.2.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hu)) t ht
  have at_door : ∀ m, (inner ℂ (x (U.S (o + m))) (y (U.S (o + m)))).im = (inner ℂ (x (U.S o)) (y (U.S o))).im := fun m => by
    induction m with
    | zero => rfl
    | succ m ih => rw [← ih]; exact step (o + m) (by omega) _ ⟨h.mono (by omega), le_rfl⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le l
  rw [e, e, step _ l s hs, at_door m]

#print axioms alone
#print axioms carried
#print axioms time
#print axioms balance
end Readout
