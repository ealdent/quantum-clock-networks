import Slopes
import Trial

/- A solution with the phases and the one time taken out, and how a trial
   solution compares with any solution that is not too steep. -/
namespace Undress
open Filter Topology Complex MeasureTheory Packet Paths Exact Runs Shared Fixed Trial Smooth Level
open scoped ContDiff

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {w : World n V} {C G : ℝ}

/-- The part of a solution that turns with the sign ε. -/
noncomputable def grow (ε : ℝ) (f v : ℝ → Shape n → V) (s : ℝ) (x : Shape n) : V := (1 / 2 : ℂ) • (f s x + (I * ε : ℂ) • v s x)
/-- What is left of it without the phases and without the one time. -/
noncomputable def still (w : World n V) (ε : ℝ) (f v : ℝ → Shape n → V) (s : ℝ) : Shape n → V :=
  dress w.U w.H ε (-phase w s) (-bend w s) (-Clock.time w.k w.q s) (grow ε f v s)

theorem dress_undo [CompleteSpace V] (U : Shape n → ℝ) (H : V →L[ℂ] V) (ε t g r : ℝ) (f : Shape n → V) : dress U H ε t g r (dress U H ε (-t) (-g) (-r) f) = f := by
  funext x
  have e : exp (-(I * ε * (t + g * U x : ℝ))) * exp (-(I * ε * (-t + -g * U x : ℝ))) = 1 := by
    rw [← exp_add, ← exp_zero]; congr 1; push_cast; ring
  simp only [dress, map_smul]
  rw [smul_smul, e, one_smul, mul_neg, turn_back]

theorem inner_dress [CompleteSpace V] {U : Shape n → ℝ} {H : V →L[ℂ] V} (sa : (H : V →ₗ[ℂ] V).IsSymmetric) (ε t g r : ℝ) (f h : Shape n → V) (x : Shape n) :
    inner ℂ (dress U H ε t g r f x) (dress U H ε t g r h x) = inner ℂ (f x) (h x) := by
  let L : V →ₗᵢ[ℂ] V := ⟨turn H (ε * r), norm_turn sa _⟩
  have l : inner ℂ (turn H (ε * r) (f x)) (turn H (ε * r) (h x)) = inner ℂ (f x) (h x) := L.inner_map_map (f x) (h x)
  have e := phase_one ε (t + g * U x)
  rw [dress, dress, inner_smul_left, inner_smul_right, ← mul_assoc, l, ← normSq_eq_conj_mul_self, normSq_eq_norm_sq, e]; simp

/-! ## States and what the energies make of them -/

/-- A wave function that can be packed. -/
def Ok (f : Shape n → V) : Prop := ContDiff ℝ ∞ f ∧ HasCompactSupport f

namespace Ok
variable {f h : Shape n → V}

theorem at_ (a : Ok f) (x : Shape n) : pack f x = f x := pack_at a.1.continuous a.2 x
theorem dir (a : Ok f) (e : Shape n) : Ok (dir e f) := ⟨dir_smooth_top a.1 e, dir_bounded a.2 e⟩
theorem high (T : Firm w C) (a : Ok f) : Ok (high w C f) := ⟨high_smooth (m := ⊤) T a.1, high_bounded a.2⟩
theorem kin (a : Ok f) : Ok (kin f) := ⟨kin_top a.1, kin_bounded a.2⟩
theorem add (a : Ok f) (b : Ok h) : Ok fun x => f x + h x := ⟨a.1.add b.1, a.2.add b.2⟩
theorem smul (a : Ok f) (c : ℂ) : Ok fun x => c • f x := ⟨a.1.const_smul c, a.2.comp_left (g := fun v => c • v) (smul_zero c)⟩
theorem sub (a : Ok f) (b : Ok h) : Ok fun x => f x - h x := ⟨a.1.sub b.1, by
  have := a.2.add (b.smul (-1)).2
  refine this.mono fun x hx => ?_
  rw [Function.mem_support] at hx ⊢; intro z; refine hx ?_
  simp only [Pi.add_apply, neg_smul, one_smul, ← sub_eq_add_neg] at z; exact z⟩

theorem dress [CompleteSpace V] (T : Firm w C) (a : Ok f) (ε t g r : ℝ) : Ok (dress w.U w.H ε t g r f) := by
  refine ⟨?_, bounded a.2 fun x hx => dress_zero _ _ _ _ (image_eq_zero_of_notMem_tsupport hx)⟩
  have e : ContDiff ℝ ∞ fun x => exp (-(I * ε * (t + g * w.U x : ℝ))) := ((contDiff_const.mul (ofRealCLM.contDiff.comp (contDiff_const.add (contDiff_const.mul T.smooth)))).neg).cexp
  exact (ContinuousLinearMap.lsmul ℝ ℂ (E := V)).isBoundedBilinearMap.contDiff.comp₂ e (((turn w.H (ε * r)).restrictScalars ℝ).contDiff.comp a.1)

theorem lift (T : Firm w C) (a : Ok f) (p q : ℝ) : Ok (Trial.lift w p q f) := by
  have hc : ContDiff ℝ ∞ fun x => ((p * w.U x : ℝ) : ℂ) := ofRealCLM.contDiff.comp (contDiff_const.mul T.smooth)
  refine ⟨((ContinuousLinearMap.lsmul ℝ ℂ (E := V)).isBoundedBilinearMap.contDiff.comp₂ hc a.1).add (((w.H.restrictScalars ℝ).contDiff.comp a.1).const_smul _), a.2.mono fun x hx => ?_⟩
  rw [Function.mem_support] at hx ⊢; intro z; exact hx (by simp only [Trial.lift, z, map_zero, smul_zero, add_zero])

end Ok

theorem pack_sub {f h : Shape n → V} (a : Ok f) (b : Ok h) : pack (fun x => f x - h x) = pack f - pack h := by
  ext x; rw [sub_at, (a.sub b).at_, a.at_, b.at_]

variable {f h : Shape n → V}

theorem norm_same (a : Ok f) (b : Ok h) (e : ∀ x, ‖f x‖ = ‖h x‖) : ‖pack f‖ = ‖pack h‖ :=
  le_antisymm (norm_mono fun x => by rw [a.at_, b.at_]; exact (e x).le) (norm_mono fun x => by rw [a.at_, b.at_]; exact (e x).ge)

theorem high_same (T : Firm w C) (a : Ok f) (b : Ok h) (e : ∀ x, ‖f x‖ = ‖h x‖) : ‖pack (high w C f)‖ = ‖pack (high w C h)‖ :=
  norm_same (a.high T) (b.high T) fun x => by simp only [Level.high, norm_smul, e]

theorem lift_sym (T : Firm w C) (a : Ok f) (b : Ok h) (p q : ℝ) : inner ℂ (pack (Trial.lift w p q f)) (pack h) = inner ℂ (pack f) (pack (Trial.lift w p q h)) := by
  rw [inner_is, inner_is]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  have s : inner ℂ (w.H (f x)) (h x) = inner ℂ (f x) (w.H (h x)) := w.sym (f x) (h x)
  rw [(a.lift T p q).at_, (b.lift T p q).at_, a.at_, b.at_, Trial.lift, Trial.lift, inner_add_left, inner_add_right, inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right, conj_ofReal, conj_ofReal, s]

/-- The energies are at most as large as the energy of the shape. -/
theorem lift_le (T : Firm w C) (a : Ok f) (p q : ℝ) : ‖pack (Trial.lift w p q f)‖ ≤ (|p| * (1 + |C|) + |q| * ‖w.H‖) * ‖pack (high w C f)‖ := by
  have k : 0 ≤ |p| * (1 + |C|) + |q| * ‖w.H‖ := by positivity
  have := norm_mono (f := pack (Trial.lift w p q f)) (g := ((|p| * (1 + |C|) + |q| * ‖w.H‖ : ℝ) : ℂ) • pack (high w C f)) fun x => by
    rw [smul_at, (a.lift T p q).at_, (a.high T).at_, norm_smul, norm_real, Real.norm_of_nonneg k, Level.high, norm_smul, norm_real, Real.norm_of_nonneg (by linarith [T.one x])]
    refine (norm_add_le _ _).trans ?_
    have u := T.one x
    have nu : |w.U x| ≤ (1 + |C|) * (w.U x + C) := by
      have h1 := neg_abs_le C
      have h2 := le_abs_self C
      have h3 := abs_nonneg C
      have h4 := mul_nonneg h3 (by linarith : 0 ≤ w.U x + C - 1)
      rw [abs_le]; constructor <;> nlinarith
    rw [norm_smul, norm_smul, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    have n0 := norm_nonneg (f x)
    have i1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left nu (abs_nonneg p)) n0
    have i2 := mul_le_mul_of_nonneg_left (w.H.le_opNorm (f x)) (abs_nonneg q)
    have i3 := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left n0 u) (by positivity : 0 ≤ |q| * ‖w.H‖)
    linarith
  rwa [norm_smul, norm_real, Real.norm_of_nonneg k] at this

/-- A phase that depends on the amplitude makes a state steeper. -/
theorem dir_le [CompleteSpace V] (T : Tame w C G) (a : Ok f) {ε : ℝ} (hε : ε * ε = 1) (t g r : ℝ) (j : Fin n) :
    ‖pack (dir (axis j) (dress w.U w.H ε t g r f))‖ ≤ ‖pack (dir (axis j) f)‖ + |g| * G * ‖pack (high w C f)‖ := by
  have hU1 : ContDiff ℝ 1 w.U := T.smooth.of_le (WithTop.coe_le_coe.mpr le_top)
  have d := (a.dress T.toFirm ε t g r).dir (axis j)
  have G0 := T.G0
  have at' : ∀ x, ‖pack (dir (axis j) (dress w.U w.H ε t g r f)) x‖ = ‖slope w.U ε g (axis j) f x‖ := fun x => by
    rw [d.at_, dir_dress hU1 ε t g r (Slopes.one_of a.1), norm_dress w.sym]
  have ok : Ok (slope w.U ε g (axis j) f) := by
    have ht : ContDiff ℝ ∞ fun x => (I * ε * g * tilt w.U (axis j) x : ℂ) := contDiff_const.mul (ofRealCLM.contDiff.comp ((T.smooth.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const))
    refine Ok.sub (a.dir (axis j)) ⟨(ContinuousLinearMap.lsmul ℝ ℂ (E := V)).isBoundedBilinearMap.contDiff.comp₂ ht a.1, a.2.mono fun x hx => ?_⟩
    rw [Function.mem_support] at hx ⊢; intro z; refine hx ?_
    show (I * ε * g * tilt w.U (axis j) x : ℂ) • f x = 0
    rw [z, smul_zero]
  have e1 : ‖pack (dir (axis j) (dress w.U w.H ε t g r f))‖ ≤ ‖pack (slope w.U ε g (axis j) f)‖ := norm_mono fun x => by rw [at' x, ok.at_]
  have e2 : ‖pack (slope w.U ε g (axis j) f) - pack (dir (axis j) f)‖ ≤ ‖((|g| * G : ℝ) : ℂ) • pack (high w C f)‖ := norm_mono fun x => by
    have u : 0 ≤ w.U x + C := by linarith [T.one x]
    rw [sub_at, ok.at_, (a.dir _).at_, smul_at, (a.high T.toFirm).at_, Fixed.slope, sub_sub_cancel_left, norm_neg, norm_smul, norm_mul, norm_mul, norm_sign hε, one_mul, norm_real, norm_real, Level.high, norm_smul, norm_smul, norm_real, norm_real,
      Real.norm_of_nonneg (by positivity : 0 ≤ |g| * G), Real.norm_of_nonneg u, Real.norm_eq_abs, Real.norm_eq_abs]
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (T.steep j x) (norm_nonneg (f x))) (abs_nonneg g)
    linarith
  rw [norm_smul, norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ |g| * G)] at e2
  have t := norm_add_le (pack (slope w.U ε g (axis j) f) - pack (dir (axis j) f)) (pack (dir (axis j) f))
  rw [sub_add_cancel] at t
  linarith

/-! ## What a trial solution misses, seen by another state -/

theorem bend_is {s : ℝ} (h : 0 < s) : |bend w s| = 1 / (2 * w.k * (w.r + 1 - w.q)) * s ^ (w.r + 1 - w.q) := by
  have k0 := w.k0
  have : 0 < w.r + 1 - w.q := by have := w.slow; linarith
  have p := Real.rpow_pos_of_pos h (w.r + 1 - w.q)
  rw [abs_of_nonneg (by simp only [bend]; positivity), bend]; ring

/-- The constant for what is missing. It depends on the universe alone. -/
noncomputable def lack (w : World n V) (C G : ℝ) : ℝ :=
  (1 + |C| + ‖w.H‖) ^ 2 / (4 * w.k ^ 3) + w.q * (1 + |C| + ‖w.H‖) / w.k ^ 2 + w.c / w.k * (n * (1 + 1 / (2 * w.k * (w.r + 1 - w.q)) * G))

theorem lack0 (T : Tame w C G) : 0 ≤ lack w C G := by
  have k0 := w.k0
  have c0 := w.c0
  have q1 := w.q1
  have G0 := T.G0
  have : 0 < w.r + 1 - w.q := by have := w.slow; linarith
  have q0 : 0 ≤ w.q := by linarith
  simp only [lack]; positivity

/-- **What a trial solution misses is small for every state that is not too
    steep.** Only one slope of each of the two states is needed. -/
theorem missed [CompleteSpace V] (T : Tame w C G) {ε : ℝ} (hε : ε * ε = 1) {φ F : Shape n → V} (a : Ok φ) (b : Ok F) {L M m s β : ℝ} (hβ : w.r + 1 - w.q ≤ β) (hm : m ≤ w.q + 2 - 2 * β) (hs : 1 ≤ s) (M0 : 0 ≤ M)
    (p1 : ‖pack (high w C φ)‖ ≤ L) (p2 : ∀ j, ‖pack (dir (axis j) φ)‖ ≤ L * s ^ β) (f1 : ‖pack (high w C F)‖ ≤ M) (f2 : ∀ j, ‖pack (dir (axis j) F)‖ ≤ M * s ^ β) :
    w.pace s * ‖inner ℂ (pack (miss w ε φ s)) (pack F)‖ ≤ lack w C G * (L * M) * s ^ (-m) := by
  have k0 := w.k0
  have c0 := w.c0
  have r0 := w.r0
  have q1 := w.q1
  have slow := w.slow
  have fast := w.fast
  have G0 := T.G0
  have H0 := norm_nonneg w.H
  have s0 : 0 < s := by linarith
  have q0 : 0 ≤ w.q := by linarith
  have L0 : 0 ≤ L := (norm_nonneg _).trans p1
  have P : ∀ p : ℝ, 0 < s ^ p := fun p => Real.rpow_pos_of_pos s0 p
  have pc := Trial.pace_pos (w := w) s0
  obtain ⟨hb1, hb2, hb3⟩ := Holds.b_pos (w := w) s0
  have b32 : w.b₃ s ≤ w.b₂ s := mul_le_mul_of_nonneg_left (less hs (by linarith)) (by positivity)
  have pr : 0 < w.r + 1 - w.q := by linarith
  set W := wave w ε φ s with hW
  have oW : Ok W := a.dress T.toFirm _ _ _ _
  have nW : ∀ x, ‖W x‖ = ‖φ x‖ := fun x => norm_dress w.sym _ _ _ _ _ x
  have hh : ‖pack (high w C W)‖ ≤ L := (high_same T.toFirm oW a nW).le.trans p1
  let h := 1 + |C| + ‖w.H‖
  have h0 : 0 ≤ h := by simp only [h]; positivity
  have le : ∀ {X : Shape n → V}, Ok X → ‖pack (Trial.lift w (w.b₂ s / 2) (w.b₃ s / 2) X)‖ ≤ w.b₂ s / 2 * h * ‖pack (high w C X)‖ := fun {X} oX => by
    refine (lift_le T.toFirm oX _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [abs_of_nonneg (by linarith : 0 ≤ w.b₂ s / 2), abs_of_nonneg (by linarith : 0 ≤ w.b₃ s / 2)]
    have := mul_le_mul_of_nonneg_right (by linarith : w.b₃ s / 2 ≤ w.b₂ s / 2) H0
    simp only [h]; linarith
  let a' := (w.r - 2 * w.q) * w.b₂ s / s / 2 / w.pace s
  let b' := -2 * w.q * w.b₃ s / s / 2 / w.pace s
  have oL := oW.lift T.toFirm (w.b₂ s / 2) (w.b₃ s / 2)
  have eq : pack (miss w ε φ s) = pack (Trial.lift w (w.b₂ s / 2) (w.b₃ s / 2) (Trial.lift w (w.b₂ s / 2) (w.b₃ s / 2) W)) + (I * ε : ℂ) • pack (Trial.lift w a' b' W) - ((w.b₁ s : ℝ) : ℂ) • pack (kin W) := by
    ext x
    have cφ := a.2
    rw [((Trial.runs (w := w) hε (top_two a.1) cφ).good s0).2.2.2.1, sub_at, add_at, smul_at, smul_at, (oL.lift T.toFirm _ _).at_, (oW.lift T.toFirm _ _).at_, oW.kin.at_]; rfl
  -- the three parts
  have t1 : ‖inner ℂ (pack (Trial.lift w (w.b₂ s / 2) (w.b₃ s / 2) (Trial.lift w (w.b₂ s / 2) (w.b₃ s / 2) W))) (pack F)‖ ≤ (w.b₂ s / 2 * h) ^ 2 * (L * M) := by
    rw [lift_sym T.toFirm oL b]
    refine (norm_inner_le_norm _ _).trans ?_
    have x1 := (le oW).trans (mul_le_mul_of_nonneg_left hh (by positivity))
    have x2 := (le b).trans (mul_le_mul_of_nonneg_left f1 (by positivity))
    exact (mul_le_mul x1 x2 (norm_nonneg _) (by positivity)).trans (le_of_eq (by ring))
  have t2 : ‖inner ℂ ((I * ε : ℂ) • pack (Trial.lift w a' b' W)) (pack F)‖ ≤ 2 * w.q * w.b₂ s / s / 2 / w.pace s * h * (L * M) := by
    refine (norm_inner_le_norm _ _).trans ?_
    rw [norm_smul, norm_sign hε, one_mul]
    have na : |a'| ≤ 2 * w.q * w.b₂ s / s / 2 / w.pace s := by
      have e : a' = -((2 * w.q - w.r) * w.b₂ s / s / 2 / w.pace s) := by simp only [a']; ring
      have z : 0 ≤ (2 * w.q - w.r) * w.b₂ s / s / 2 / w.pace s := by have : 0 ≤ 2 * w.q - w.r := by linarith
                                                                     positivity
      rw [e, abs_neg, abs_of_nonneg z]; gcongr; linarith
    have nb : |b'| ≤ 2 * w.q * w.b₂ s / s / 2 / w.pace s := by
      have e : b' = -(2 * w.q * w.b₃ s / s / 2 / w.pace s) := by simp only [b']; ring
      rw [e, abs_neg, abs_of_nonneg (by positivity)]; gcongr
    have x1 : ‖pack (Trial.lift w a' b' W)‖ ≤ 2 * w.q * w.b₂ s / s / 2 / w.pace s * h * L := by
      refine (lift_le T.toFirm oW _ _).trans (mul_le_mul ?_ hh (norm_nonneg _) (by positivity))
      have := mul_le_mul_of_nonneg_right na (by positivity : 0 ≤ 1 + |C|)
      have := mul_le_mul_of_nonneg_right nb H0
      simp only [h]; linarith
    exact (mul_le_mul x1 ((low_norm T.toFirm (top_two b.1) b.2).trans f1) (norm_nonneg _) (by positivity)).trans (le_of_eq (by ring))
  let J := 1 / (2 * w.k * (w.r + 1 - w.q))
  have J0 : 0 ≤ J := by simp only [J]; positivity
  have t3 : ‖inner ℂ (((w.b₁ s : ℝ) : ℂ) • pack (kin W)) (pack F)‖ ≤ w.b₁ s * (n * (1 + J * G)) * (s ^ β) ^ 2 * (L * M) := by
    rw [inner_smul_left, conj_ofReal, norm_mul, norm_real, Real.norm_of_nonneg hb1, ← kin_sym (top_two oW.1) oW.2 (top_two b.1) b.2, kin_with (top_two oW.1) oW.2 (top_two b.1) b.2]
    have one : ∀ j, ‖inner ℂ (pack (dir (axis j) W)) (pack (dir (axis j) F))‖ ≤ (1 + J * G) * (s ^ β) ^ 2 * (L * M) := fun j => by
      refine (norm_inner_le_norm _ _).trans ?_
      have y := dir_le T a hε (phase w s) (bend w s) (Clock.time w.k w.q s) j
      have y1 : ‖pack (dir (axis j) W)‖ ≤ (1 + J * G) * s ^ β * L := by
        refine y.trans ?_
        rw [bend_is s0]
        have k1 := mul_le_mul_of_nonneg_left p1 (by have := P (w.r + 1 - w.q); positivity : 0 ≤ J * s ^ (w.r + 1 - w.q) * G)
        have k2 := mul_le_mul_of_nonneg_left (less hs hβ) (by positivity : 0 ≤ J * G * L)
        have k3 := p2 j
        simp only [J] at *; linarith
      exact (mul_le_mul y1 (f2 j) (norm_nonneg _) (by have := P β; positivity)).trans (le_of_eq (by ring))
    have := (norm_sum_le Finset.univ fun j => inner ℂ (pack (dir (axis j) W)) (pack (dir (axis j) F))).trans (Finset.sum_le_sum fun j _ => one j)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    exact (mul_le_mul_of_nonneg_left this hb1).trans (le_of_eq (by ring))
  have sum : ‖inner ℂ (pack (miss w ε φ s)) (pack F)‖ ≤ ((w.b₂ s / 2 * h) ^ 2 + 2 * w.q * w.b₂ s / s / 2 / w.pace s * h + w.b₁ s * (n * (1 + J * G)) * (s ^ β) ^ 2) * (L * M) := by
    rw [eq, inner_sub_left, inner_add_left]
    refine (norm_sub_le _ _).trans ?_
    have := norm_add_le (inner ℂ (pack (Trial.lift w (w.b₂ s / 2) (w.b₃ s / 2) (Trial.lift w (w.b₂ s / 2) (w.b₃ s / 2) W))) (pack F)) (inner ℂ ((I * ε : ℂ) • pack (Trial.lift w a' b' W)) (pack F))
    linarith
  -- the powers
  have x1 : w.pace s * (w.b₂ s / 2 * h) ^ 2 = h ^ 2 / (4 * w.k ^ 3) * s ^ (2 * w.r - 3 * w.q) := by
    have : s ^ (2 * w.r - 3 * w.q) = s ^ w.q * (s ^ (w.r - 2 * w.q) * s ^ (w.r - 2 * w.q)) := by rw [← Real.rpow_add s0, ← Real.rpow_add s0]; ring_nf
    simp only [World.pace, World.b₂]; rw [this]; field_simp; ring
  have x2 : w.pace s * (2 * w.q * w.b₂ s / s / 2 / w.pace s * h) = w.q * h / w.k ^ 2 * s ^ (w.r - 2 * w.q - 1) := by
    have : s ^ (w.r - 2 * w.q - 1) = s ^ (w.r - 2 * w.q) / s := by rw [Real.rpow_sub_one s0.ne']
    have hp := pc.ne'
    rw [this]; field_simp; simp only [World.b₂]; field_simp
  have x3 : w.pace s * (w.b₁ s * (n * (1 + J * G)) * (s ^ β) ^ 2) = w.c / w.k * (n * (1 + J * G)) * s ^ (2 * β - w.q - 2) := by
    have : s ^ (2 * β - w.q - 2) = s ^ w.q * (s ^ (-2 * w.q - 2) * (s ^ β * s ^ β)) := by
      rw [← Real.rpow_add s0, ← Real.rpow_add s0, ← Real.rpow_add s0]; ring_nf
    simp only [World.pace, World.b₁]; rw [this]; field_simp
  have y1 : s ^ (2 * w.r - 3 * w.q) ≤ s ^ (-m) := less hs (by linarith)
  have y2 : s ^ (w.r - 2 * w.q - 1) ≤ s ^ (-m) := less hs (by linarith)
  have y3 : s ^ (2 * β - w.q - 2) ≤ s ^ (-m) := less hs (by linarith)
  have z1 := mul_le_mul_of_nonneg_left y1 (by positivity : 0 ≤ h ^ 2 / (4 * w.k ^ 3))
  have z2 := mul_le_mul_of_nonneg_left y2 (by positivity : 0 ≤ w.q * h / w.k ^ 2)
  have z3 := mul_le_mul_of_nonneg_left y3 (by positivity : 0 ≤ w.c / w.k * (n * (1 + J * G)))
  calc _ ≤ w.pace s * (((w.b₂ s / 2 * h) ^ 2 + 2 * w.q * w.b₂ s / s / 2 / w.pace s * h + w.b₁ s * (n * (1 + J * G)) * (s ^ β) ^ 2) * (L * M)) := mul_le_mul_of_nonneg_left sum pc.le
    _ = (w.pace s * (w.b₂ s / 2 * h) ^ 2 + w.pace s * (2 * w.q * w.b₂ s / s / 2 / w.pace s * h) + w.pace s * (w.b₁ s * (n * (1 + J * G)) * (s ^ β) ^ 2)) * (L * M) := by ring
    _ ≤ (h ^ 2 / (4 * w.k ^ 3) * s ^ (-m) + w.q * h / w.k ^ 2 * s ^ (-m) + w.c / w.k * (n * (1 + J * G)) * s ^ (-m)) * (L * M) := by
        rw [x1, x2, x3]; exact mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg L0 M0)
    _ = _ := by simp only [lack, h, J]; ring

#print axioms dress_undo
#print axioms inner_dress
#print axioms dir_le
#print axioms missed
end Undress
