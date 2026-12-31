import ModularTime.AreaMove

/-!
Critical exponents without Bessel functions or an exact WKB fixed point.
The two histories compared here are the two slices of the same family
of uncentered physical second moments.
-/
noncomputable section
namespace ModularTime.Gowdy.WKB
open Real Set Filter
open scoped Topology
set_option maxHeartbeats 1200000

variable {s t z p : ℝ} {j : ℕ → ℕ} {d : ℕ} {w : Waves} {n : ℕ}

theorem quiet {e : ℕ → ℝ} (hd : 0 < d) (he : ∀ i, 0 ≤ e i)
    (h : budget p e) (hp : (d:ℝ) ≤ p+1) :
    ∃ j : ℕ → ℕ, Tendsto j atTop atTop ∧
      Tendsto (fun i => e (j i)/(tick (j i))^d) atTop (𝓝 0) := by
  have hl : ((d-1:ℕ) : ℝ) ≤ p := by rw [Nat.cast_sub hd,Nat.cast_one];linarith
  have hs := (budget.nat (a:=d-1)).mp (h.lower hl)
  have hu (i : ℕ) : ∃ k ≥ i, e k/(tick k)^d ≤ tick i := by
    by_contra! hn
    have hi := tick_pos i
    have bad : Summable (fun k => tick i * tick k) := by
      apply Summable.of_norm_bounded_eventually_nat hs
      filter_upwards [eventually_ge_atTop i] with k hk
      have hh := tick_pos k
      rw [Real.norm_eq_abs,abs_of_pos (by positivity)]
      refine (mul_le_mul_of_nonneg_right (hn k hk).le hh.le).trans_eq ?_
      rw [show (tick k)^d = (tick k)^(d-1)*tick k by rw [← pow_succ,Nat.sub_add_cancel hd]]
      field_simp
    exact no_tick ((bad.mul_left (tick i)⁻¹).congr (fun k => by field_simp))
  choose j hj hb using hu
  exact ⟨j,tendsto_atTop_mono hj tendsto_id,
    squeeze_zero (fun i => div_nonneg (he _) (pow_pos (tick_pos _) _).le) hb small_tick⟩

/-- Scale the angular estimate with a physical third covariance. -/
theorem scaled_cross {A B V : Cov} (ha : A.ground) (hb : B.ground) (hv : V.phys)
    (h : ℝ) :
    (2*(B.loss V/h - A.loss B/h - A.loss V/h) - A.loss B/h * A.loss V)^2 ≤
      (A.loss B/h*(A.loss B+4))*(A.loss V/h*(A.loss V+4)) := by
  have he : 2*(B.loss V/h - A.loss B/h - A.loss V/h) - A.loss B/h * A.loss V =
      (2*(B.loss V - A.loss B - A.loss V) - A.loss B * A.loss V)/h := by ring
  rw [he,div_pow]
  exact (div_le_div_of_nonneg_right (Cov.angular ha hb hv) (sq_nonneg h)).trans_eq (by ring)

/-- Along any subsequence quiet for order n, the excess relative to the
next order has a strictly positive, area-dependent leading coefficient. -/
theorem quiet_profile (hz : 0 < z) (hj : Tendsto j atTop atTop)
    (he : Tendsto (fun i => lossAt n w z (j i)/(tick (j i))^(2*order n)) atTop (𝓝 0)) :
    Tendsto (fun i => lossAt (n+1) w z (j i)/(tick (j i))^(2*order n)) atTop
      (𝓝 ((coeff n)^2/z^(2*order n))) := by
  let D := 2*order n
  let A := family (iter n) z
  let B := family (iter (n+1)) z
  let X (i : ℕ) := (A (j i)).loss (B (j i))
  let Y (i : ℕ) := lossAt n w z (j i)
  let Z (i : ℕ) := lossAt (n+1) w z (j i)
  let T (i : ℕ) := (tick (j i))^D
  let a := (coeff n)^2/z^D
  have hd : 0 < D := Nat.mul_pos (by decide) (order_pos n)
  have hT : Tendsto T atTop (𝓝 0) := by
    have ht : Tendsto (fun i => tick (j i)) atTop (𝓝 0) := small_tick.comp hj
    simpa [zero_pow hd.ne'] using ht.pow D
  have hx : Tendsto (fun i => X i/T i) atTop (𝓝 a) := by
    have h : Tendsto (fun k => (B k).loss (A k)/(tick k)^D) atTop (𝓝 a) := next_profile n hz
    exact (h.comp hj).congr' (Eventually.of_forall fun i => by
      dsimp [X,T,Function.comp_def,Cov.loss];rw [Cov.symm])
  have hy : Tendsto (fun i => Y i/T i) atTop (𝓝 0) := he
  have hX : Tendsto X atTop (𝓝 0) := by
    have h := hx.mul hT
    rw [mul_zero] at h
    exact h.congr' (Eventually.of_forall fun i => div_mul_cancel₀ _ (pow_ne_zero _ (tick_pos _).ne'))
  have hY : Tendsto Y atTop (𝓝 0) := by
    have h := hy.mul hT
    rw [zero_mul] at h
    exact h.congr' (Eventually.of_forall fun i => div_mul_cancel₀ _ (pow_ne_zero _ (tick_pos _).ne'))
  let err (i : ℕ) := 2*(Z i/T i - X i/T i - Y i/T i) - X i/T i * Y i
  have herr : Tendsto err atTop (𝓝 0) := by
    have hu := (hx.mul (hX.add_const 4)).mul (hy.mul (hY.add_const 4))
    rw [zero_mul,mul_zero] at hu
    have hv : Tendsto (fun i => (err i)^2) atTop (𝓝 0) :=
      squeeze_zero (fun _ => sq_nonneg _) (fun i =>
        scaled_cross (family_ground (iter n) z (j i)) (family_ground (iter (n+1)) z (j i))
          (physical (w (j i)) hz) (T i)) hu
    rw [tendsto_zero_iff_abs_tendsto_zero]
    simpa only [Real.sqrt_sq_eq_abs,Real.sqrt_zero,Function.comp_def] using hv.sqrt
  have result := (((herr.add (hx.mul hY)).div_const 2).add hx).add hy
  simp only [mul_zero,zero_add,zero_div,add_zero] at result
  change Tendsto (fun i => Z i/T i) atTop (𝓝 a)
  exact result.congr' (Eventually.of_forall fun i => by unfold err;ring)

end ModularTime.Gowdy.WKB
