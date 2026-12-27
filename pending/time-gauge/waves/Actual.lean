import Clocked

/- Every solution of the constraint itself settles, if what else acts on the
   matter is gentle: it thins out, and it depends smoothly on the waves. -/
namespace Actual
open Filter Topology Complex MeasureTheory Packet Paths Exact Runs Fixed Trial Equation Smooth Level Stands Slopes Undress
open scoped ContDiff

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- **What may act on the matter besides the constant energy.** It may depend on
    the size and on the amplitudes of the waves. It and its slopes fall like
    s^(-p). -/
structure Gentle (D : ℝ → Shape n → V →L[ℂ] V) (d p : ℝ) : Prop where
  smooth : Sm D
  d0 : 0 ≤ d
  small : ∀ s, 1 ≤ s → ∀ x, ‖D s x‖ ≤ d * s ^ (-p)
  slope : ∀ s, 1 ≤ s → ∀ x j, ‖fderiv ℝ (D s) x (axis j)‖ ≤ d * s ^ (-p)
  curve : ∀ s, 1 ≤ s → ∀ x j, ‖fderiv ℝ (fun y => fderiv ℝ (D s) y (axis j)) x (axis j)‖ ≤ d * s ^ (-p)

/-! ## Quantities of the matter that depend on the amplitudes -/

theorem on_smooth {m : ℕ∞} {M : Shape n → V →L[ℂ] V} {f : Shape n → V} (hM : ContDiff ℝ m M) (hf : ContDiff ℝ m f) : ContDiff ℝ m fun x => M x (f x) :=
  ((ContinuousLinearMap.restrictScalarsL ℂ V V ℝ ℝ).contDiff.comp hM).clm_apply hf

theorem on_ok {M : Shape n → V →L[ℂ] V} {f : Shape n → V} (hM : ContDiff ℝ ∞ M) (o : Ok f) : Ok fun x => M x (f x) :=
  ⟨on_smooth (m := ⊤) hM o.1, o.2.mono fun x hx => by
    rw [Function.mem_support] at hx ⊢; intro z; exact hx (by rw [z, map_zero])⟩

theorem on_le {M : Shape n → V →L[ℂ] V} {f : Shape n → V} (hM : ContDiff ℝ ∞ M) (o : Ok f) {c : ℝ} (c0 : 0 ≤ c) (h : ∀ x, ‖M x‖ ≤ c) :
    ‖pack fun x => M x (f x)‖ ≤ c * ‖pack f‖ := by
  have := norm_mono (f := pack fun x => M x (f x)) (g := ((c : ℝ) : ℂ) • pack f) fun x => by
    rw [(on_ok hM o).at_, smul_at, o.at_, norm_smul, norm_real, Real.norm_of_nonneg c0]
    exact ((M x).le_opNorm _).trans (mul_le_mul_of_nonneg_right (h x) (norm_nonneg _))
  rwa [norm_smul, norm_real, Real.norm_of_nonneg c0] at this

theorem dir_on {M : Shape n → V →L[ℂ] V} {f : Shape n → V} (hM : ContDiff ℝ 1 M) (hf : ContDiff ℝ 1 f) (e x : Shape n) :
    dir e (fun x => M x (f x)) x = M x (dir e f x) + fderiv ℝ M x e (f x) := by
  have a := ((ContinuousLinearMap.restrictScalarsL ℂ V V ℝ ℝ).hasFDerivAt (x := M x)).comp x (hM.differentiable le_rfl x).hasFDerivAt
  have b := a.clm_apply (hf.differentiable le_rfl x).hasFDerivAt
  show fderiv ℝ _ x e = _
  rw [show (fun x => M x (f x)) = fun x => (ContinuousLinearMap.restrictScalarsL ℂ V V ℝ ℝ (M x)) (f x) from rfl]
  exact (congrArg (fun L : Shape n →L[ℝ] V => L e) b.fderiv).trans rfl

theorem slope_top {M : Shape n → V →L[ℂ] V} (hM : ContDiff ℝ ∞ M) (e : Shape n) : ContDiff ℝ ∞ fun x => fderiv ℝ M x e :=
  (hM.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem op_one {M : Shape n → V →L[ℂ] V} (hM : ContDiff ℝ ∞ M) : ContDiff ℝ 1 M := hM.of_le (WithTop.coe_le_coe.mpr le_top)

/-- The kinetic energy of the waves after a quantity that depends on them. -/
theorem kin_on {M : Shape n → V →L[ℂ] V} {f : Shape n → V} (hM : ContDiff ℝ ∞ M) (hf : ContDiff ℝ ∞ f) (x : Shape n) :
    kin (fun x => M x (f x)) x = M x (kin f x) - ∑ j, ((2 : ℂ) • fderiv ℝ M x (axis j) (dir (axis j) f x) + fderiv ℝ (fun y => fderiv ℝ M y (axis j)) x (axis j) (f x)) := by
  have d2 : ∀ e : Shape n, dir e (dir e fun x => M x (f x)) x = M x (dir e (dir e f) x) + ((2 : ℂ) • fderiv ℝ M x e (dir e f x) + fderiv ℝ (fun y => fderiv ℝ M y e) x e (f x)) := fun e => by
    have h1 : dir e (fun x => M x (f x)) = fun x => M x (dir e f x) + fderiv ℝ M x e (f x) := funext fun x => dir_on (op_one hM) (one_of hf) e x
    have hd := one_of (dir_smooth_top hf e)
    have hs := slope_top hM e
    rw [h1, dir_add (on_smooth (m := 1) (op_one hM) hd) (on_smooth (m := 1) (op_one hs) (one_of hf)), dir_on (op_one hM) hd, dir_on (op_one hs) (one_of hf)]
    module
  simp only [kin, d2, map_neg, map_sum]
  rw [Finset.sum_add_distrib]; abel

theorem sum_at {ι : Type*} (t : Finset ι) (F : ι → States n V) (x : Shape n) : (∑ j ∈ t, F j) x = ∑ j ∈ t, F j x := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t h ih => rw [Finset.sum_insert h, Finset.sum_insert h, add_at, ih]

/-- The slopes are not larger than the kinetic energy allows. -/
theorem slope_le {f : Shape n → V} (o : Ok f) (j : Fin n) : ‖pack (dir (axis j) f)‖ ^ 2 ≤ ‖pack f‖ * ‖pack (kin f)‖ := by
  have k := kin_with (top_two o.1) o.2 (top_two o.1) o.2
  have r : (inner ℂ (pack f) (pack (kin f))).re = ∑ j, ‖pack (dir (axis j) f)‖ ^ 2 := by
    rw [k, re_sum]; exact Finset.sum_congr rfl fun j _ => inner_self_eq_norm_sq (𝕜 := ℂ) _
  have s := Finset.single_le_sum (f := fun j => ‖pack (dir (axis j) f)‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ j)
  rw [← r] at s
  exact s.trans ((re_le_norm _).trans (norm_inner_le_norm _ _))

variable {w : World n V} {C G : ℝ}

/-- **The level of a quantity times a state** is controlled by the level of the
    state. -/
theorem level_on (T : Tame w C G) {s : ℝ} (s0 : 0 < s) (g : n * G ^ 2 / 4 * thin w s ≤ 1 / 4) (t1 : thin w s ≤ 1) {M : Shape n → V →L[ℂ] V} (hM : ContDiff ℝ ∞ M) {f : Shape n → V} (o : Ok f) {c : ℝ} (c0 : 0 ≤ c)
    (h0 : ∀ x, ‖M x‖ ≤ c) (h1 : ∀ x j, ‖fderiv ℝ M x (axis j)‖ ≤ c) (h2 : ∀ x j, ‖fderiv ℝ (fun y => fderiv ℝ M y (axis j)) x (axis j)‖ ≤ c) :
    ‖pack (level w C s fun x => M x (f x))‖ ≤ c * (1 + 6 * n) * ‖pack (level w C s f)‖ := by
  have th := thin0 (w := w) s0
  obtain ⟨-, k1, k2⟩ := Level.parts T s0 g o.1 o.2
  have l0 := norm_nonneg (pack (level w C s f))
  have hf : ‖pack f‖ ≤ 2 * ‖pack (level w C s f)‖ := (low_norm T.toFirm (top_two o.1) o.2).trans (abs_le_of_sq_le_sq' (by nlinarith) (by linarith)).2
  have ol : Ok (level w C s f) := ⟨level_top T.toFirm o.1, level_bounded o.2⟩
  have oM := on_ok hM o
  have olM : Ok (level w C s fun x => M x (f x)) := ⟨level_top T.toFirm oM.1, level_bounded oM.2⟩
  have o1 : ∀ j, Ok fun x => fderiv ℝ M x (axis j) (dir (axis j) f x) := fun j => on_ok (slope_top hM _) (o.dir _)
  have o2 : ∀ j, Ok fun x => fderiv ℝ (fun y => fderiv ℝ M y (axis j)) x (axis j) (f x) := fun j => on_ok (slope_top (slope_top hM _) _) o
  have e : pack (level w C s fun x => M x (f x)) = pack (fun x => M x (level w C s f x)) -
      ∑ j, ((2 : ℂ) • ((thin w s : ℝ) : ℂ) • pack (fun x => fderiv ℝ M x (axis j) (dir (axis j) f x)) + ((thin w s : ℝ) : ℂ) • pack (fun x => fderiv ℝ (fun y => fderiv ℝ M y (axis j)) x (axis j) (f x))) := by
    ext x
    rw [olM.at_, sub_at, sum_at, (on_ok hM ol).at_]
    simp only [add_at, smul_at]
    simp only [(o1 _).at_, (o2 _).at_, level, high, kin_on hM o.1, map_add, map_smul]
    rw [smul_sub, Finset.smul_sum]
    have : ∀ j, ((thin w s : ℝ) : ℂ) • ((2 : ℂ) • fderiv ℝ M x (axis j) (dir (axis j) f x) + fderiv ℝ (fun y => fderiv ℝ M y (axis j)) x (axis j) (f x)) =
      (2 : ℂ) • ((thin w s : ℝ) : ℂ) • fderiv ℝ M x (axis j) (dir (axis j) f x) + ((thin w s : ℝ) : ℂ) • fderiv ℝ (fun y => fderiv ℝ M y (axis j)) x (axis j) (f x) := fun j => by module
    simp only [this]; abel
  have small : ∀ j, thin w s * ‖pack (dir (axis j) f)‖ ≤ 2 * ‖pack (level w C s f)‖ := fun j => by
    rw [norm_smul, norm_real, Real.norm_of_nonneg th] at k1
    refine (abs_le_of_sq_le_sq' ?_ (by linarith)).2
    have a1 := mul_le_mul_of_nonneg_left (slope_le o j) (sq_nonneg (thin w s))
    have a2 := mul_le_mul hf k1 (mul_nonneg th (norm_nonneg _)) (by linarith)
    have a3 := mul_le_mul t1 a2 (mul_nonneg (norm_nonneg _) (mul_nonneg th (norm_nonneg _))) zero_le_one
    nlinarith
  have each : ∀ j, ‖(2 : ℂ) • ((thin w s : ℝ) : ℂ) • pack (fun x => fderiv ℝ M x (axis j) (dir (axis j) f x)) + ((thin w s : ℝ) : ℂ) • pack (fun x => fderiv ℝ (fun y => fderiv ℝ M y (axis j)) x (axis j) (f x))‖ ≤ 6 * c * ‖pack (level w C s f)‖ := fun j => by
    have a1 := on_le (slope_top hM _) (o.dir (axis j)) c0 fun x => h1 x j
    have a2 := on_le (slope_top (slope_top hM _) _) o c0 fun x => h2 x j
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, norm_smul, norm_real, Real.norm_of_nonneg th, show ‖(2 : ℂ)‖ = 2 by norm_num]
    have b1 := mul_le_mul_of_nonneg_left a1 th
    have b2 := mul_le_mul_of_nonneg_left (small j) c0
    have b3 := mul_le_mul t1 a2 (norm_nonneg _) zero_le_one
    have b4 := mul_le_mul_of_nonneg_left hf c0
    nlinarith
  rw [e]
  calc _ ≤ c * ‖pack (level w C s f)‖ + ∑ _j : Fin n, 6 * c * ‖pack (level w C s f)‖ :=
        (norm_sub_le _ _).trans (add_le_add (on_le hM ol c0 h0) ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => each j)))
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-! ## The disturbance of a solution is quiet -/

theorem fallen (w : World n V) {a b p m s : ℝ} (a0 : 0 ≤ a) (b0 : 0 ≤ b) (m1 : m ≤ w.q + p) (m2 : m ≤ w.q + 2) (hs : 1 ≤ s) :
    w.pace s * (w.b₃ s * (a * s ^ (-p) + b * s ^ (-2 : ℝ))) ≤ (a + b) / w.k * s ^ (-m) := by
  have s0 : 0 < s := by linarith
  have k0 := w.k0
  have y1 : s ^ (-w.q + -p) ≤ s ^ (-m) := less hs (by linarith)
  have y2 : s ^ (-w.q + -2) ≤ s ^ (-m) := less hs (by linarith)
  have eq : w.pace s * (w.b₃ s * (a * s ^ (-p) + b * s ^ (-2 : ℝ))) = (a * s ^ (-w.q + -p) + b * s ^ (-w.q + -2)) / w.k := by
    have : s ^ (-w.q) = s ^ w.q * s ^ (-2 * w.q) := by rw [← Real.rpow_add s0]; ring_nf
    rw [Real.rpow_add s0, Real.rpow_add s0, this]; simp only [World.pace, World.b₃]; field_simp
  rw [eq, div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ k0.le
  have := mul_le_mul_of_nonneg_left y1 a0
  have := mul_le_mul_of_nonneg_left y2 b0
  linarith

/-- The amplitude of a smooth solution is smooth. -/
theorem amp_smooth {Ψ : ℝ → Shape n → V} (h : Sm Ψ) : Sm (amp w Ψ) := (size_fac (pow_fac (Real.sqrt w.k) (w.q / 2))).smul h

/-- What follows from the size of the universe alone. -/
noncomputable def own (w : World n V) : ℝ := w.q / 2 * (w.q / 2 + 1)

variable {D : ℝ → Shape n → V →L[ℂ] V} {Ψ Ψ' : ℝ → Shape n → V} {d p m : ℝ}

/-- **The disturbance of every smooth solution is quiet**, if what else acts on
    the matter is gentle. -/
theorem quiet (T : Tame w C G) (hD : Gentle D d p) (a : Solves w D Ψ Ψ') (hΨ : Sm Ψ) (m0 : 1 < m) (m1 : m ≤ w.q + p) (m2 : m ≤ w.q + 2) :
    Quiet w C (amp w Ψ) (rest w D Ψ) ((d * (1 + 6 * n) + own w) / w.k) m := by
  have k0 := w.k0
  have q1 := w.q1
  have d0 := hD.d0
  have r0 := w.r0
  have o0 : 0 ≤ own w := by simp only [own]; positivity
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have dn : d ≤ d * (1 + 6 * n) := le_mul_of_one_le_right d0 (by linarith)
  have R := Equation.runs hD.smooth.cont a
  have ok : ∀ s, 0 < s → Ok (amp w Ψ s) := fun s s0 => ⟨(amp_smooth hΨ).slice s0, (R.good s0).1⟩
  have sq : ∀ s : ℝ, 0 < s → w.q / 2 / s * (w.q / 2 / s + 1 / s) = own w * s ^ (-2 : ℝ) := fun s s0 => by
    rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]; simp only [own]; field_simp
  have P : ∀ {s : ℝ}, 0 < s → ∀ p : ℝ, 0 < s ^ p := fun h p => Real.rpow_pos_of_pos h p
  have b3 : ∀ {s : ℝ}, 0 < s → 0 ≤ w.b₃ s := fun h => (Holds.b_pos (w := w) h).2.2
  have oD : ∀ s, 0 < s → Ok fun x => D s x (amp w Ψ s x) := fun s s0 => on_ok (hD.smooth.slice s0) (ok s s0)
  have oκ : ∀ s, 0 < s → Ok fun x => ((own w * s ^ (-2 : ℝ) : ℝ) : ℂ) • amp w Ψ s x := fun s s0 => (ok s s0).smul _
  have re : ∀ s, 0 < s → rest w D Ψ s = fun x => ((w.b₃ s : ℝ) : ℂ) • (D s x (amp w Ψ s x) + ((own w * s ^ (-2 : ℝ) : ℝ) : ℂ) • amp w Ψ s x) := fun s s0 => by
    funext x; rw [rest, sq s s0]
  have or : ∀ s, 0 < s → Ok (rest w D Ψ s) := fun s s0 => by rw [re s s0]; exact ((oD s s0).add (oκ s s0)).smul _
  refine ⟨by positivity, m0, m2, fun s hs => ?_, ?_, fun s hs j => ?_⟩
  · refine (rest_small hD.smooth.cont d0 hD.small m1 m2 a hs).trans ?_
    have := P (by linarith : 0 < s) (-m)
    gcongr
    rfl
  · have e1 := dies (n * G ^ 2 / 4 * w.c) (by linarith : -(w.r + 2) < 0) (by norm_num : (0 : ℝ) < 1 / 4)
    have e2 := dies w.c (by linarith : -(w.r + 2) < 0) zero_lt_one
    filter_upwards [e1, e2, eventually_ge_atTop 1] with s g t1 hs
    have s0 : 0 < s := by linarith
    have g' : n * G ^ 2 / 4 * thin w s ≤ 1 / 4 := by simp only [thin]; linarith
    have ol : ∀ {f : Shape n → V}, Ok f → Ok (level w C s f) := fun o => ⟨level_top T.toFirm o.1, level_bounded o.2⟩
    have e : pack (level w C s (rest w D Ψ s)) = ((w.b₃ s : ℝ) : ℂ) • (pack (level w C s fun x => D s x (amp w Ψ s x)) + ((own w * s ^ (-2 : ℝ) : ℝ) : ℂ) • pack (level w C s (amp w Ψ s))) := by
      ext x
      rw [(ol (or s s0)).at_, smul_at, add_at, smul_at, (ol (oD s s0)).at_, (ol (ok s s0)).at_, re s s0]
      have k1 := Equation.kin_scale (top_two ((oD s s0).add (oκ s s0)).1) ((w.b₃ s : ℝ) : ℂ) x
      have k2 := kin_add (top_two (oD s s0).1) (top_two (ok s s0).1) ((own w * s ^ (-2 : ℝ) : ℝ) : ℂ) x
      simp only [level, high]; rw [k1, k2]; module
    have b := level_on T s0 g' t1 (hD.smooth.slice s0) (ok s s0) (mul_nonneg d0 (P s0 (-p)).le) (hD.small s hs) (hD.slope s hs) (hD.curve s hs)
    have pc := Stands.pace_pos (w := w) s0
    have κ0 : 0 ≤ own w * s ^ (-2 : ℝ) := mul_nonneg o0 (P s0 _).le
    have l0 := norm_nonneg (pack (level w C s (amp w Ψ s)))
    have f := mul_le_mul_of_nonneg_right (fallen w (by positivity : 0 ≤ d * (1 + 6 * n)) o0 m1 m2 hs) l0
    rw [e, norm_smul, norm_real, Real.norm_of_nonneg (b3 s0)]
    have c := norm_add_le (pack (level w C s fun x => D s x (amp w Ψ s x))) (((own w * s ^ (-2 : ℝ) : ℝ) : ℂ) • pack (level w C s (amp w Ψ s)))
    rw [norm_smul, norm_real, Real.norm_of_nonneg κ0] at c
    have c' : ‖pack (level w C s fun x => D s x (amp w Ψ s x)) + ((own w * s ^ (-2 : ℝ) : ℝ) : ℂ) • pack (level w C s (amp w Ψ s))‖ ≤ (d * (1 + 6 * n) * s ^ (-p) + own w * s ^ (-2 : ℝ)) * ‖pack (level w C s (amp w Ψ s))‖ := by linarith
    calc _ ≤ w.pace s * (w.b₃ s * ((d * (1 + 6 * n) * s ^ (-p) + own w * s ^ (-2 : ℝ)) * ‖pack (level w C s (amp w Ψ s))‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left c' (b3 s0)) pc.le
      _ = w.pace s * (w.b₃ s * (d * (1 + 6 * n) * s ^ (-p) + own w * s ^ (-2 : ℝ))) * ‖pack (level w C s (amp w Ψ s))‖ := by ring
      _ ≤ _ := f
      _ = _ := by ring
  · have s0 : 0 < s := by linarith
    have pc := Stands.pace_pos (w := w) s0
    have κ0 : 0 ≤ own w * s ^ (-2 : ℝ) := mul_nonneg o0 (P s0 _).le
    have o := ok s s0
    have hM := hD.smooth.slice s0
    have q1 := on_ok hM (o.dir (axis j))
    have q2 := on_ok (slope_top hM (axis j)) o
    have e : pack (dir (axis j) (rest w D Ψ s)) = ((w.b₃ s : ℝ) : ℂ) • (pack (fun x => D s x (dir (axis j) (amp w Ψ s) x)) + pack (fun x => fderiv ℝ (D s) x (axis j) (amp w Ψ s x)) + ((own w * s ^ (-2 : ℝ) : ℝ) : ℂ) • pack (dir (axis j) (amp w Ψ s))) := by
      ext x
      rw [((or s s0).dir _).at_, smul_at, add_at, add_at, smul_at, q1.at_, q2.at_, (o.dir _).at_, re s s0,
        dir_scale (one_of ((oD s s0).add (oκ s s0)).1), dir_add (one_of (oD s s0).1) (one_of (oκ s s0).1), dir_on (op_one hM) (one_of o.1), dir_scale (one_of o.1)]
    have d1 := on_le hM (o.dir (axis j)) (mul_nonneg d0 (P s0 (-p)).le) (hD.small s hs)
    have d2 := on_le (slope_top hM (axis j)) o (mul_nonneg d0 (P s0 (-p)).le) fun x => hD.slope s hs x j
    have u := norm_nonneg (pack (dir (axis j) (amp w Ψ s)))
    have v := norm_nonneg (pack (amp w Ψ s))
    have f := mul_le_mul_of_nonneg_right (fallen w (by positivity : 0 ≤ d * (1 + 6 * n)) o0 m1 m2 hs) (add_nonneg u v)
    rw [e, norm_smul, norm_real, Real.norm_of_nonneg (b3 s0)]
    have c := norm_add₃_le (a := pack (fun x => D s x (dir (axis j) (amp w Ψ s) x))) (b := pack (fun x => fderiv ℝ (D s) x (axis j) (amp w Ψ s x))) (c := ((own w * s ^ (-2 : ℝ) : ℝ) : ℂ) • pack (dir (axis j) (amp w Ψ s)))
    rw [norm_smul, norm_real, Real.norm_of_nonneg κ0] at c
    have dp := mul_le_mul_of_nonneg_right dn (P s0 (-p)).le
    have c' := c.trans (show _ ≤ (d * (1 + 6 * n) * s ^ (-p) + own w * s ^ (-2 : ℝ)) * (‖pack (dir (axis j) (amp w Ψ s))‖ + ‖pack (amp w Ψ s)‖) by
      have h1 := mul_le_mul_of_nonneg_right dp (add_nonneg u v)
      have h2 := mul_nonneg κ0 v
      linarith)
    calc _ ≤ w.pace s * (w.b₃ s * ((d * (1 + 6 * n) * s ^ (-p) + own w * s ^ (-2 : ℝ)) * (‖pack (dir (axis j) (amp w Ψ s))‖ + ‖pack (amp w Ψ s)‖))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left c' (b3 s0)) pc.le
      _ = w.pace s * (w.b₃ s * (d * (1 + 6 * n) * s ^ (-p) + own w * s ^ (-2 : ℝ))) * (‖pack (dir (axis j) (amp w Ψ s))‖ + ‖pack (amp w Ψ s)‖) := by ring
      _ ≤ _ := f
      _ = _ := by ring

#print axioms kin_on
#print axioms slope_le
#print axioms level_on
#print axioms quiet
end Actual
