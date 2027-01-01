import Spread

/- The energy of the waves on their own scale, for every kind of homogeneous
   space: it grows more slowly than any power of the size. -/
namespace Second
open Filter Topology Complex MeasureTheory Packet Paths Exact Runs Fixed Smooth Level Stands Slopes Undress Weigh Spread
open scoped ContDiff

variable {n N : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {w : World n V} {C a b : ℝ} {e : Fin N → Shape n} {f v ρ : ℝ → Shape n → V}

/-- **The energy of the shape is fair**: it is smooth and has a lowest value, and
    it curves upwards at most as much as itself and as the exponentials of the
    amplitudes that light can reach. -/
structure Fair (w : World n V) (C a b : ℝ) (e : Fin N → Shape n) : Prop extends Firm w C where
  a0 : 0 ≤ a
  b0 : 0 ≤ b
  curve : ∀ x, ∑ j, tilt (tilt w.U (axis j)) (axis j) x ≤ a * (w.U x + C) + b * ∑ i, expo (e i) x ^ 2
  cone : ∀ i, 2 * (Real.sqrt w.c * ‖e i‖) ≤ w.r + 2

/-! ## The two energies can cancel only where the shape curves -/

theorem put_sym {g : Shape n → ℝ} (hg : ContDiff ℝ ∞ g) {f h : Shape n → V} (of : Ok f) (oh : Ok h) : inner ℂ (pack f) (pack (put g h)) = inner ℂ (pack (put g f)) (pack h) := by
  rw [inner_is, inner_is]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  rw [of.at_, oh.at_, (put_ok hg oh).at_, (put_ok hg of).at_, put, put, inner_smul_left, inner_smul_right, conj_ofReal]

theorem pack_add {f h : Shape n → V} (of : Ok f) (oh : Ok h) : pack (fun x => f x + h x) = pack f + pack h := by
  ext x; rw [add_at, (of.add oh).at_, of.at_, oh.at_]

/-- Twice the product of a slope with the state times a weight. -/
theorem half {g : Shape n → ℝ} (hg : ContDiff ℝ ∞ g) {f : Shape n → V} (o : Ok f) (j : Fin n) :
    2 * (inner ℂ (pack (dir (axis j) f)) (pack (put g f))).re = -(inner ℂ (pack f) (pack (put (tilt g (axis j)) f))).re := by
  have oh := put_ok hg o
  have p := parts (one_of o.1) o.2 (one_of oh.1) oh.2 (axis j)
  have k : pack (dir (axis j) (put g f)) = pack (put g (dir (axis j) f)) + pack (put (tilt g (axis j)) f) := by
    rw [← pack_add (put_ok hg (o.dir _)) (put_ok (tilt_top hg _) o)]; congr 1; funext x; exact dir_put (real_one hg) (one_of o.1) _ x
  rw [k, inner_add_right, put_sym hg o (o.dir _)] at p
  have r := congrArg re p
  have s : (inner ℂ (pack (put g f)) (pack (dir (axis j) f))).re = (inner ℂ (pack (dir (axis j) f)) (pack (put g f))).re := inner_re_symm (𝕜 := ℂ) _ _
  rw [add_re, neg_re, s] at r
  linarith

/-- **The two energies cancel at most as much as the shape curves.** -/
theorem virial (F : Fair w C a b e) {f : Shape n → V} (o : Ok f) :
    -(1 / 2 * (a * ‖pack (high w C f)‖ ^ 2 + b * ∑ i, ‖pack (put (expo (e i)) f)‖ ^ 2)) ≤ (inner ℂ (pack (kin f)) (pack (high w C f))).re := by
  have T := F.toFirm
  have oP := o.high T
  have ht : ∀ j, ContDiff ℝ ∞ (tilt w.U (axis j)) := fun j => tilt_top T.smooth _
  have oh : ∀ j, Ok (put (tilt w.U (axis j)) f) := fun j => put_ok (ht j) o
  have ob : ∀ j, Ok (put (tilt (tilt w.U (axis j)) (axis j)) f) := fun j => put_ok (tilt_top (ht j) _) o
  have sum : (inner ℂ (pack (kin f)) (pack (high w C f))).re = ∑ j, (inner ℂ (pack (dir (axis j) f)) (pack (dir (axis j) (high w C f)))).re := by
    rw [← kin_sym (top_two o.1) o.2 (top_two oP.1) oP.2, kin_with (top_two o.1) o.2 (top_two oP.1) oP.2, re_sum]
  have one : ∀ j, -(1 / 2 * (inner ℂ (pack f) (pack (put (tilt (tilt w.U (axis j)) (axis j)) f))).re) ≤ (inner ℂ (pack (dir (axis j) f)) (pack (dir (axis j) (high w C f)))).re := fun j => by
    have k : pack (dir (axis j) (high w C f)) = pack (high w C (dir (axis j) f)) + pack (put (tilt w.U (axis j)) f) := by
      rw [← pack_add ((o.dir _).high T) (oh j)]; congr 1; funext x; exact dir_high T (one_of o.1) _ x
    have pos : 0 ≤ (inner ℂ (pack (dir (axis j) f)) (pack (high w C (dir (axis j) f)))).re := by
      rw [re_is]
      refine integral_nonneg fun x => ?_
      simp only [Pi.zero_apply]
      rw [(o.dir _).at_, ((o.dir _).high T).at_, high, inner_smul_right, re_ofReal_mul]
      have : (inner ℂ (dir (axis j) f x) (dir (axis j) f x)).re = ‖dir (axis j) f x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
      rw [this]; exact mul_nonneg (by linarith [T.one x]) (sq_nonneg _)
    rw [k, inner_add_right, add_re]
    have := half (ht j) o j
    linarith
  have all : ∑ j, (inner ℂ (pack f) (pack (put (tilt (tilt w.U (axis j)) (axis j)) f))).re ≤ a * ‖pack (high w C f)‖ ^ 2 + b * ∑ i, ‖pack (put (expo (e i)) f)‖ ^ 2 := by
    have l : ∑ j, (inner ℂ (pack f) (pack (put (tilt (tilt w.U (axis j)) (axis j)) f))).re = ∫ x, (∑ j, tilt (tilt w.U (axis j)) (axis j) x) * ‖f x‖ ^ 2 := by
      rw [Finset.sum_congr rfl fun j _ => re_is _ _, ← integral_finset_sum _ fun j _ => re_fits _ _]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [o.at_, (ob j).at_, put, inner_smul_right, re_ofReal_mul]
      congr 1; exact inner_self_eq_norm_sq (𝕜 := ℂ) _
    have oe : ∀ i, Ok (put (expo (e i)) f) := fun i => put_ok (expo_smooth _) o
    have r : a * (inner ℂ (pack f) (pack (high w C f))).re + b * ∑ i, ‖pack (put (expo (e i)) f)‖ ^ 2 = ∫ x, (a * (w.U x + C) + b * ∑ i, expo (e i) x ^ 2) * ‖f x‖ ^ 2 := by
      rw [re_is, ← integral_const_mul, Finset.sum_congr rfl fun i _ => norm_is _, ← integral_finset_sum _ fun i _ => sq_fits _, ← integral_const_mul,
        ← integral_add ((re_fits _ _).const_mul _) ((integrable_finset_sum _ fun i _ => sq_fits _).const_mul _)]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only
      have ex : ∀ i, ‖pack (put (expo (e i)) f) x‖ ^ 2 = expo (e i) x ^ 2 * ‖f x‖ ^ 2 := fun i => by rw [(oe i).at_, norm_put, mul_pow, sq_abs]
      simp only [ex]
      rw [o.at_, oP.at_, high, inner_smul_right, re_ofReal_mul, show (inner ℂ (f x) (f x)).re = ‖f x‖ ^ 2 from inner_self_eq_norm_sq (𝕜 := ℂ) _, ← Finset.sum_mul]
      ring
    have up : (inner ℂ (pack f) (pack (high w C f))).re ≤ ‖pack (high w C f)‖ ^ 2 := by
      refine ((le_abs_self _).trans ((abs_re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) _ _))).trans ?_
      rw [sq]; exact mul_le_mul_of_nonneg_right (low_norm T (top_two o.1) o.2) (norm_nonneg _)
    rw [l]
    refine le_trans ?_ (add_le_add_right (mul_le_mul_of_nonneg_left up F.a0) _)
    rw [r]
    have co : ∀ {g : Shape n → ℝ}, Continuous g → Integrable fun x => g x * ‖f x‖ ^ 2 := fun {g} cg =>
      (cg.mul (o.1.continuous.norm.pow 2)).integrable_of_hasCompactSupport (o.2.mono fun x hx => by
        rw [Function.mem_support] at hx ⊢; intro z; exact hx (by rw [z, norm_zero]; ring))
    refine integral_mono (co (continuous_finset_sum _ fun j _ => (tilt_top (ht j) _).continuous)) (co ?_) fun x => mul_le_mul_of_nonneg_right (F.curve x) (sq_nonneg _)
    exact (continuous_const.mul (T.smooth.continuous.add continuous_const)).add (continuous_const.mul (continuous_finset_sum _ fun i _ => (expo_smooth (e i)).continuous.pow 2))
  rw [sum]
  have := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => one j
  rw [Finset.sum_neg_distrib, ← Finset.mul_sum] at this
  linarith

/-- What this gives for two states K and P. -/
theorem split {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] {K P : F} {γ Γ : ℝ} (h : -(γ * ‖P‖ ^ 2 + Γ) ≤ (inner ℂ K P).re) (g : γ ≤ 1 / 4) :
    ‖K‖ ^ 2 ≤ ‖P + K‖ ^ 2 + 2 * Γ ∧ ‖P‖ ^ 2 ≤ 2 * ‖P + K‖ ^ 2 + 4 * Γ := by
  have e : ‖P + K‖ ^ 2 = ‖P‖ ^ 2 + 2 * (inner ℂ K P).re + ‖K‖ ^ 2 := by
    have s : (inner ℂ P K).re = (inner ℂ K P).re := inner_re_symm (𝕜 := ℂ) P K
    rw [← s]; exact norm_add_sq (𝕜 := ℂ) P K
  have := mul_le_mul_of_nonneg_right g (sq_nonneg ‖P‖)
  have k0 := sq_nonneg ‖K‖
  have p0 := sq_nonneg ‖P‖
  constructor <;> nlinarith

/-- **The parts and the whole**, when the weights stay below Γ. -/
theorem parted (F : Fair w C a b e) {s Γ : ℝ} (s0 : 0 < s) (g : 1 / 2 * a * thin w s ≤ 1 / 4) {f : Shape n → V} (o : Ok f) (h : 1 / 2 * b * thin w s * ∑ i, ‖pack (put (expo (e i)) f)‖ ^ 2 ≤ Γ) :
    -(1 / 2 * a * thin w s * ‖pack (high w C f)‖ ^ 2 + Γ) ≤ (inner ℂ (((thin w s : ℝ) : ℂ) • pack (kin f)) (pack (high w C f))).re ∧
    ‖((thin w s : ℝ) : ℂ) • pack (kin f)‖ ^ 2 ≤ ‖pack (level w C s f)‖ ^ 2 + 2 * Γ ∧ ‖pack (high w C f)‖ ^ 2 ≤ 2 * ‖pack (level w C s f)‖ ^ 2 + 4 * Γ := by
  have k : -(1 / 2 * a * thin w s * ‖pack (high w C f)‖ ^ 2 + Γ) ≤ (inner ℂ (((thin w s : ℝ) : ℂ) • pack (kin f)) (pack (high w C f))).re := by
    rw [inner_smul_left, conj_ofReal, re_ofReal_mul]
    have := mul_le_mul_of_nonneg_left (virial F o) (thin0 (w := w) s0)
    linarith
  rw [level_pack F.toFirm o.1 o.2]
  exact ⟨k, split k g⟩

/-- **The thinning of the kinetic energy takes energy away**, up to parts that die
    out and up to a part that adds at most 4 p α Γ. -/
theorem worked {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] {Kf Kv Pv R : F} {p al be γ A N Γ : ℝ} (p0 : 0 ≤ p) (a0 : 0 ≤ al) (a1 : al ≤ 1) (b0 : 0 ≤ be) (γ0 : 0 ≤ γ) (N0 : 0 ≤ N) (ΓN : Γ ≤ N ^ 2)
    (h1 : ‖Pv + Kv - (al : ℂ) • Kf‖ ≤ N) (h2 : ‖Kf‖ ≤ 2 * N) (h3 : -(γ * ‖Pv‖ ^ 2 + Γ) ≤ (inner ℂ Kv Pv).re) (h4 : ‖Pv‖ ^ 2 ≤ 2 * ‖Pv + Kv‖ ^ 2 + 4 * Γ) (h5 : p * ‖R‖ ≤ A * (2 * N)) :
    -(2 * p * (inner ℂ (Pv + Kv - (al : ℂ) • Kf) (R + ((2 * al : ℝ) : ℂ) • Kv - (be : ℂ) • Kf)).re) ≤ 2 * (2 * A + 2 * (p * al) * (22 * γ + al ^ 2) + 2 * (p * be)) * N ^ 2 + 4 * (p * al) * Γ := by
  set W := Pv + Kv - (al : ℂ) • Kf with hW
  have e : (inner ℂ W (R + ((2 * al : ℝ) : ℂ) • Kv - (be : ℂ) • Kf)).re = (inner ℂ W R).re + 2 * al * (inner ℂ W Kv).re - be * (inner ℂ W Kf).re := by
    rw [inner_sub_right, inner_add_right, inner_smul_right, inner_smul_right, sub_re, add_re, re_ofReal_mul, re_ofReal_mul]
  have cs : ∀ X Y : F, |(inner ℂ X Y).re| ≤ ‖X‖ * ‖Y‖ := fun X Y => (abs_re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) X Y)
  have i1 : -(p * (inner ℂ W R).re) ≤ N * (A * (2 * N)) := by
    have := (neg_le_abs _).trans (cs W R)
    have k := mul_le_mul_of_nonneg_left this p0
    have l := mul_le_mul h1 h5 (by positivity) N0
    linarith
  have np : ‖Pv + Kv‖ ≤ 3 * N := by
    have : Pv + Kv = W + (al : ℂ) • Kf := by rw [hW]; abel
    rw [this]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_real, Real.norm_of_nonneg a0]
    have := mul_le_mul a1 h2 (norm_nonneg _) zero_le_one
    linarith
  have p2 : ‖Pv‖ ^ 2 ≤ 22 * N ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) np 2
    nlinarith
  have i2 : -((22 * γ + al ^ 2) * N ^ 2 + Γ) ≤ (inner ℂ W Kv).re := by
    have s : (inner ℂ W Kv).re = (inner ℂ Kv Pv).re + ‖Kv‖ ^ 2 - al * (inner ℂ Kf Kv).re := by
      have s1 : (inner ℂ Pv Kv).re = (inner ℂ Kv Pv).re := inner_re_symm (𝕜 := ℂ) Pv Kv
      have s2 : (inner ℂ Kv Kv).re = ‖Kv‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) Kv
      rw [hW, inner_sub_left, inner_add_left, inner_smul_left, conj_ofReal, sub_re, add_re, re_ofReal_mul, s1, s2]
    have k := (le_abs_self _).trans (cs Kf Kv)
    have k1 := mul_le_mul_of_nonneg_left k a0
    have k2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (norm_nonneg Kv)) a0
    have k3 := mul_le_mul_of_nonneg_left p2 γ0
    rw [s]
    nlinarith [sq_nonneg (‖Kv‖ - al * N)]
  have i3 : (inner ℂ W Kf).re ≤ N * (2 * N) := ((le_abs_self _).trans (cs W Kf)).trans (mul_le_mul h1 h2 (norm_nonneg _) N0)
  have j2 := mul_le_mul_of_nonneg_left i2 (mul_nonneg p0 a0)
  have j3 := mul_le_mul_of_nonneg_left i3 (mul_nonneg p0 b0)
  rw [e]
  nlinarith

#print axioms virial
#print axioms parted
#print axioms worked
end Second
