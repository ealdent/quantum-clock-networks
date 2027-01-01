import Twoweights
import Cutlight
import Allstrong
import Mattermoves

/- **States that never change, with bounds that do not depend on the cut.** The interaction is cut off at `M` quanta (`Cutlight.cut`). For every large energy `X` there is a state with one sharp energy in which all waves have many quanta at once, with a chance near one (`cut_state`). How large `X` must be, and all bounds for the state, are the same for all `M`. This was not so in `Allstrong.box_state`, because the size of the cut interaction grows with `M`. The proof uses `Twoweights`: a mean energy is enough, and the cut interaction has the mean zero in every state with fixed numbers of quanta. -/
namespace Cutstates
open scoped InnerProductSpace ComplexConjugate
open ContinuousLinearMap
open OneTime (turn)
open Inlight (Evolves)
open Waveclocks (Field energy law)
open Twolists Fulllists Geomcount Twoweights Cutlight

/-- How small the part of the energy of the waves is that is given to the interaction. Here `d` is the number of the waves. -/
noncomputable def part (d : ℕ) (ε : ℝ) : ℝ := ε / (8 * (d + 1))

theorem part_pos (d : ℕ) {ε : ℝ} (e0 : 0 < ε) : 0 < part d ε := by unfold part; positivity

theorem part_le (d : ℕ) {ε : ℝ} (e1 : ε < 1) : part d ε ≤ 1 / 8 := by
  rw [part, div_le_iff₀ (by positivity)]
  have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  linarith

/-- The powers of `1 - part d ε` stay near one. -/
theorem part_pow (d : ℕ) {ε : ℝ} (e0 : 0 < ε) (e1 : ε < 1) : ((1 - part d ε) ^ d)⁻¹ ≤ 1 + ε / 4 := by
  have h := one_add_mul_le_pow (a := -part d ε) (by linarith [part_le d e1]) d
  have k : d * part d ε ≤ ε / 8 := by
    have d0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    rw [part, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  rw [← sub_eq_add_neg] at h
  rw [inv_le_iff_one_le_mul₀ (pow_pos (by linarith [part_le d e1]) d)]
  nlinarith

/-- The exponential function near zero. -/
theorem exp_near {x ε : ℝ} (e0 : 0 < ε) (e1 : ε < 1) (h : x ≤ ε / 16) : Real.exp x ≤ 1 + ε / 8 := by
  have a := Real.add_one_le_exp (-x)
  have b : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
  have p := Real.exp_pos x
  nlinarith

theorem log_one {ε : ℝ} (e0 : 0 < ε) (e1 : ε < 1) : 1 ≤ Real.log (16 / ε) := by
  rw [Real.le_log_iff_exp_le (by positivity)]
  have h : (16 : ℝ) ≤ 16 / ε := by rw [le_div_iff₀ e0]; linarith
  have a := Real.add_one_le_exp (-(1 / 2))
  have b : Real.exp (-(1 / 2)) * Real.exp (1 / 2) = 1 := by rw [← Real.exp_add]; simp
  have c : Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by rw [← Real.exp_add]; norm_num
  have p := Real.exp_pos (1 / 2)
  have q : Real.exp (1 / 2) ≤ 2 := by nlinarith
  nlinarith

theorem two_pow (d : ℕ) : (2 : ℝ) ^ d ≤ Real.exp d := by
  have := pow_le_pow_left₀ zero_le_two (by have := Real.add_one_le_exp 1; linarith : (2 : ℝ) ≤ Real.exp 1) d
  rwa [← Real.exp_nat_mul, mul_one] at this

/-- The numbers fit together. -/
theorem numbers {ε r p : ℝ} (e0 : 0 < ε) (e1 : ε < 1) (p0 : 0 ≤ p) (hr : r ≤ 1 + ε / 8) (hp : p ≤ 1 + ε / 4) : (1 - ε + ε / 16) * (r * p) < 1 - 2 / (8 / ε) := by
  have h : r * p ≤ (1 + ε / 8) * (1 + ε / 4) := mul_le_mul hr hp p0 (by linarith)
  have k := mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ 1 - ε + ε / 16)
  have e : 2 / (8 / ε) = ε / 4 := by field_simp; norm_num
  rw [e]
  nlinarith [mul_pos e0 e0, mul_pos (mul_pos e0 e0) e0]

variable {κ : Type*} [Fintype κ] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] {f : κ → ℝ} {R : ℝ → W ≃ₗᵢ[ℂ] W} {h : W →L[ℂ] W}

/-- What the interaction can change at most, for the part of the energy above. `c` is a bound for the energies of the matter. -/
noncomputable def shift (f : κ → ℝ) (A : κ → W →L[ℂ] W) (c ε : ℝ) : ℝ := c + (∑ k, ‖A k‖ ^ 2 / f k) / part (Fintype.card κ) ε

/-- **From here on the energy `X` is large.** It depends on the frequencies, on the strengths of single quanta, on a bound `c` for the energies of the matter and on `ε`. -/
noncomputable def enough (f : κ → ℝ) (A : κ → W →L[ℂ] W) (c ε : ℝ) : ℝ := 16 * (shift f A c ε + c) / ε

/-- The energy of the state that is found is at most this, and the mean energy of the waves at most twice this. -/
noncomputable def top (d : ℕ) (ε X : ℝ) : ℝ := 2 * X * (d + Real.log (16 / ε))

/-- The patterns with many quanta in all waves have enough of the weight. -/
theorem fits [DecidableEq κ] {ι : Type*} [Fintype ι] [Nonempty ι] (pos : ∀ k, 0 < f k) {c : ι → ℝ} {C D ε X : ℝ} (hc : ∀ i, |c i| ≤ C) (C0 : 0 ≤ C) (D0 : 0 ≤ D) (e0 : 0 < ε) (e1 : ε < 1) (X0 : 0 < X) (big : 16 * (D + C) / ε ≤ X) :
    (1 - ε) * (Real.exp (1 / X * D) * (whole f (1 / X * (1 - part (Fintype.card κ) ε)) * ∑ i, Real.exp (-(1 / X * (1 - part (Fintype.card κ) ε)) * c i))) + Real.exp (-(1 / X / 2 * top (Fintype.card κ) ε X)) * (Real.exp (1 / X / 2 * D) * (whole f (1 / X / 2 * (1 - part (Fintype.card κ) ε)) * ∑ i, Real.exp (-(1 / X / 2 * (1 - part (Fintype.card κ) ε)) * c i))) < ∑ x ∈ range (least f X (8 / ε)) (most f X (8 / ε)) ×ˢ Finset.univ, Real.exp (-(1 / X) * (energy f x.1 + c x.2)) := by
  set d := Fintype.card κ with hd
  set η := part d ε with hη
  have η0 : 0 < η := part_pos d e0
  have η1 : η ≤ 1 / 8 := part_le d e1
  have β0 : 0 < 1 / X := by positivity
  have a0 : 0 < 1 - η := by linarith
  set K := ∑ i, Real.exp (-(1 / X) * c i) with hK
  have K0 : 0 < K := Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  set Y := whole f (1 / X) with hY
  have Y0 : 0 < Y := whole_pos β0 pos
  have weights : ∀ a, 0 < a → a ≤ 1 → whole f (1 / X * a) * ∑ i, Real.exp (-(1 / X * a) * c i) ≤ (a ^ d)⁻¹ * Y * (Real.exp (1 / X * C) * K) := fun a a0 a1 => by
    refine mul_le_mul (whole_bend β0 a0 a1 pos) ?_ (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) (by positivity)
    rw [hK, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have k1 := (abs_le.mp (hc i)).2
    have k2 := mul_le_mul_of_nonneg_left k1 (mul_nonneg β0.le (sub_nonneg.mpr a1))
    have k3 : 1 / X * (1 - a) * C ≤ 1 / X * C := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right β0.le (by linarith)) C0
    linarith
  set P := ((1 - η) ^ d)⁻¹ with hP
  have P0 : 0 < P := by positivity
  have P1 : P ≤ 1 + ε / 4 := part_pow d e0 e1
  set r := Real.exp (1 / X * (D + C)) with hr
  have r1 : r ≤ 1 + ε / 8 := exp_near e0 e1 (by
    rw [one_div_mul_eq_div, div_le_iff₀ X0]
    rw [div_le_iff₀ e0] at big
    linarith)
  have lg := log_one e0 e1
  have w1 := weights (1 - η) a0 (by linarith)
  have w2 := weights ((1 - η) / 2) (by positivity) (by linarith)
  rw [show 1 / X * ((1 - η) / 2) = 1 / X / 2 * (1 - η) by ring] at w2
  have p2 : (((1 - η) / 2) ^ d)⁻¹ = 2 ^ d * P := by rw [div_pow, inv_div, div_eq_mul_inv]
  rw [p2] at w2
  have t1 : (1 - ε) * (Real.exp (1 / X * D) * (whole f (1 / X * (1 - η)) * ∑ i, Real.exp (-(1 / X * (1 - η)) * c i))) ≤ (1 - ε) * (r * P) * (Y * K) := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left w1 (Real.exp_pos _).le) (by linarith)).trans_eq ?_
    rw [hr, mul_add, Real.exp_add]
    ring
  have small : Real.exp (-(1 / X / 2 * top d ε X)) * 2 ^ d ≤ ε / 16 := by
    have : 1 / X / 2 * top d ε X = d + Real.log (16 / ε) := by rw [top]; field_simp
    rw [this, neg_add, Real.exp_add, Real.exp_neg (Real.log _), Real.exp_log (by positivity), inv_div]
    have k := mul_le_mul_of_nonneg_left (two_pow d) (Real.exp_pos (-(d : ℝ))).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at k
    calc _ = Real.exp (-(d : ℝ)) * 2 ^ d * (ε / 16) := by ring
      _ ≤ 1 * (ε / 16) := mul_le_mul_of_nonneg_right k (by positivity)
      _ = _ := one_mul _
  have half : Real.exp (1 / X / 2 * D) ≤ Real.exp (1 / X * D) := Real.exp_le_exp.mpr (by
    have : 0 ≤ 1 / X * D := mul_nonneg β0.le (D0)
    linarith)
  have t2 : Real.exp (-(1 / X / 2 * top d ε X)) * (Real.exp (1 / X / 2 * D) * (whole f (1 / X / 2 * (1 - η)) * ∑ i, Real.exp (-(1 / X / 2 * (1 - η)) * c i))) ≤ ε / 16 * (r * P) * (Y * K) := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul half w2 (mul_nonneg (whole_pos (by positivity) pos).le (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)) (Real.exp_pos _).le) (Real.exp_pos _).le).trans ?_
    calc _ = Real.exp (-(1 / X / 2 * top d ε X)) * 2 ^ d * (r * P * (Y * K)) := by rw [hr, mul_add, Real.exp_add]; ring
      _ ≤ ε / 16 * (r * P * (Y * K)) := mul_le_mul_of_nonneg_right small (by have := Real.exp_pos (1 / X * (D + C)); positivity)
      _ = _ := by ring
  have m2 : (2 : ℝ) ≤ 8 / ε := by rw [le_div_iff₀ e0]; linarith
  rw [Geomcount.split]
  have k := mul_le_mul_of_nonneg_right (share pos X0 m2) K0.le
  have num := mul_lt_mul_of_pos_right (numbers e0 e1 P0.le r1 P1) (mul_pos Y0 K0)
  linarith

theorem top_low (d : ℕ) {ε X : ℝ} (e0 : 0 < ε) (e1 : ε < 1) (X0 : 0 ≤ X) : 2 * X ≤ top d ε X := by
  have d0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have := log_one e0 e1
  exact le_mul_of_one_le_right (by positivity) (by linarith)

theorem small_shift {D C ε X : ℝ} (D0 : 0 ≤ D) (C0 : 0 ≤ C) (e0 : 0 < ε) (e1 : ε < 1) (big : 16 * (D + C) / ε ≤ X) : D + C ≤ X / 16 := by
  rw [div_le_iff₀ e0] at big
  nlinarith

/-- The bounds for the energies at the end. -/
theorem ends {η m L D C T X t : ℝ} (η0 : 0 ≤ η) (η1 : η ≤ 1 / 8) (T0 : 0 ≤ T) (low : (1 - η) * m ≤ L + D) (near : |T - m| ≤ C) (small : D + C ≤ X / 16) (ht : 2 * X ≤ t) (hL : L ≤ t) : T ≤ 2 * t ∧ T ≤ 2 * (L + (D + C)) := by
  have n := (abs_le.mp near).2
  have C0 := (abs_nonneg _).trans near
  have k := mul_le_mul_of_nonneg_left (by linarith : T - C ≤ m) (by linarith : 0 ≤ 1 - η)
  have k1 := mul_le_mul_of_nonneg_right η1 T0
  have k2 := mul_nonneg η0 C0
  have k3 := mul_nonneg (by linarith : 0 ≤ 1 - η) T0
  constructor <;> nlinarith

omit [CompleteSpace W] in
/-- A level of the matter has an energy that is not larger than the size of the energy `h`. -/
theorem level_le (hh : ∀ w t, HasDerivAt (fun t => (R t).symm w) (Complex.I • (R t).symm (h w)) t) {w : W} (one : ‖w‖ = 1) {c : ℝ} (hw : ∀ t, R t w = turn (-c * t) • w) : |c| ≤ ‖h‖ := by
  have back : ∀ t, (R t).symm w = turn (c * t) • w := fun t => by
    apply (R t).injective
    rw [LinearIsometryEquiv.apply_symm_apply, map_smul, hw, smul_smul, ← OneTime.turn_add]
    simp [turn]
  have d := hh w 0
  simp only [back] at d
  have e := congrArg norm (d.unique ((Anyroom.turn_moves c 0).smul_const w))
  rw [norm_smul, LinearIsometryEquiv.norm_map, Complex.norm_I, one_mul, norm_smul, norm_mul, norm_mul, Complex.norm_I, OneTime.turn_norm, Complex.norm_real, Real.norm_eq_abs, one, one_mul, mul_one, mul_one] at e
  rw [← e]
  simpa [one] using h.le_opNorm w

omit [Fintype κ] in
/-- The mean of the energy of the patterns in a state, from the chances of all patterns and levels. -/
theorem mean_parts [Countable κ] [FiniteDimensional ℂ W] {ι : Type*} [Fintype ι] (w : OrthonormalBasis ι ℂ W) {c : ι → ℝ} {C : ℝ} (hc : ∀ i, |c i| ≤ C) {Φ : Field κ W} (one : ‖Φ‖ = 1) {m : ℝ} (mean : HasSum (fun x : (κ →₀ ℕ) × ι => (energy f x.1 + c x.2) * ‖⟪bare w x, Φ⟫_ℂ‖ ^ 2) m) : ∃ T, HasSum (fun n => energy f n * ‖Φ n‖ ^ 2) T ∧ |T - m| ≤ C := by
  have flip : ∀ x : (κ →₀ ℕ) × ι, ‖⟪Φ, bare w x⟫_ℂ‖ = ‖⟪bare w x, Φ⟫_ℂ‖ := fun x => norm_inner_symm _ _
  have all := chances (free_full (κ := κ) w) one
  simp only [flip] at all
  have le : ∀ x : (κ →₀ ℕ) × ι, |c x.2 * ‖⟪bare w x, Φ⟫_ℂ‖ ^ 2| ≤ C * ‖⟪bare w x, Φ⟫_ℂ‖ ^ 2 := fun x => by
    rw [abs_mul, abs_of_nonneg (sq_nonneg ‖⟪bare w x, Φ⟫_ℂ‖)]
    exact mul_le_mul_of_nonneg_right (hc _) (sq_nonneg _)
  have s : Summable fun x : (κ →₀ ℕ) × ι => c x.2 * ‖⟪bare w x, Φ⟫_ℂ‖ ^ 2 := (all.summable.mul_left C).of_norm_bounded le
  have far : |∑' x : (κ →₀ ℕ) × ι, c x.2 * ‖⟪bare w x, Φ⟫_ℂ‖ ^ 2| ≤ C := by
    rw [abs_le]
    constructor
    · have := hasSum_le (fun x => (abs_le.mp (le x)).1) ((all.mul_left C).neg) s.hasSum
      linarith
    · have := hasSum_le (fun x => (abs_le.mp (le x)).2) s.hasSum (all.mul_left C)
      linarith
  refine ⟨m - ∑' x : (κ →₀ ℕ) × ι, c x.2 * ‖⟪bare w x, Φ⟫_ℂ‖ ^ 2, ?_, by rwa [sub_sub_cancel_left, abs_neg]⟩
  have d := mean.sub s.hasSum
  refine (d.congr_fun fun x => ?_ : HasSum (fun x : (κ →₀ ℕ) × ι => energy f x.1 * ‖⟪bare w x, Φ⟫_ℂ‖ ^ 2) _).prod_fiberwise fun n => ?_
  · ring
  · simp only [bare_inner]
    rw [← w.sum_sq_norm_inner_right (Φ n), Finset.mul_sum]
    exact hasSum_fintype _

/-- **Two complete lists of states with sharp energies.** The states `b i` have the sharp energies `E i`, and the states `e j` have the sharp energies `L j` after a change `H` of the energy. The mean of the change in each `b i` is zero. Then the chances have the properties that `Twoweights.heavy` needs. -/
theorem tied {V B J : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] {b : B → V} {e : J → V} (fb : Full b) (fe : Full e) {H : V →L[ℂ] V} (sym : adjoint H = H) {E : B → ℝ} {L : J → ℝ} (tie : ∀ i j, ((L j - E i : ℝ) : ℂ) * ⟪b i, e j⟫_ℂ = ⟪b i, H (e j)⟫_ℂ) (none : ∀ i, ⟪b i, H (b i)⟫_ℂ = 0) :
    (∀ i, HasSum (fun j => ‖⟪b i, e j⟫_ℂ‖ ^ 2) 1) ∧ (∀ j, HasSum (fun i => ‖⟪b i, e j⟫_ℂ‖ ^ 2) 1) ∧ (∀ i, HasSum (fun j => L j * ‖⟪b i, e j⟫_ℂ‖ ^ 2) (E i)) ∧ ∀ j, HasSum (fun i => E i * ‖⟪b i, e j⟫_ℂ‖ ^ 2) (L j - (⟪e j, H (e j)⟫_ℂ).re) := by
  have rows : ∀ i, HasSum (fun j => ‖⟪b i, e j⟫_ℂ‖ ^ 2) 1 := fun i => chances fe (fb.ortho.1 i)
  have cols : ∀ j, HasSum (fun i => ‖⟪b i, e j⟫_ℂ‖ ^ 2) 1 := fun j => by
    have := chances fb (fe.ortho.1 j)
    simpa only [norm_inner_symm (e j)] using this
  refine ⟨rows, cols, fun i => ?_, fun j => ?_⟩
  · have k := (fe.inner (H (b i)) (b i)).mapL Complex.reCLM
    rw [← inner_conj_symm, none, map_zero, map_zero] at k
    have t := k.add ((rows i).mul_left (E i))
    rw [zero_add, mul_one] at t
    refine t.congr_fun fun j => ?_
    have s : ⟪H (b i), e j⟫_ℂ = ((L j - E i : ℝ) : ℂ) * ⟪b i, e j⟫_ℂ := by rw [tie, ← adjoint_inner_left, sym]
    rw [s, ← inner_conj_symm (e j), mul_assoc, Complex.mul_conj, Complex.reCLM_apply, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    ring
  · have k := (fb.inner (e j) (H (e j))).mapL Complex.reCLM
    have t := ((cols j).mul_left (L j)).sub k
    rw [mul_one, Complex.reCLM_apply] at t
    refine t.congr_fun fun i => ?_
    rw [← tie, ← inner_conj_symm (e j), mul_left_comm, mul_comm (conj _), Complex.mul_conj, Complex.reCLM_apply, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    ring

/-- Both together: one state of the second list has many quanta in all waves, and its energy is not large. -/
theorem chosen [DecidableEq κ] {ι J : Type*} [Fintype ι] [Nonempty ι] (pos : ∀ k, 0 < f k) {c : ι → ℝ} {C D ε X : ℝ} (hc : ∀ i, |c i| ≤ C) (C0 : 0 ≤ C) (D0 : 0 ≤ D) (e0 : 0 < ε) (e1 : ε < 1) (X0 : 0 < X) (big : 16 * (D + C) / ε ≤ X) {q : (κ →₀ ℕ) × ι → J → ℝ} {L m : J → ℝ}
    (q0 : ∀ i j, 0 ≤ q i j) (rows : ∀ i, HasSum (q i) 1) (cols : ∀ j, HasSum (fun i => q i j) 1) (into : ∀ i, HasSum (fun j => L j * q i j) (energy f i.1 + c i.2)) (back : ∀ j, HasSum (fun i => (energy f i.1 + c i.2) * q i j) (m j)) (low : ∀ j, (1 - part (Fintype.card κ) ε) * m j ≤ L j + D) :
    ∃ j, 1 - ε < ∑ n ∈ range (least f X (8 / ε)) (most f X (8 / ε)), ∑ i, q (n, i) j ∧ L j ≤ top (Fintype.card κ) ε X := by
  have a0 : 0 < 1 - part (Fintype.card κ) ε := by linarith [part_le (Fintype.card κ) e1]
  obtain ⟨j, hj, le⟩ := Twoweights.heavy (β := 1 / X) q0 rows cols into back low (by positivity) (all_at_most (mul_pos (by positivity) a0) pos c) (all_at_most (mul_pos (by positivity) a0) pos c) _ (by linarith) (fits pos hc C0 D0 e0 e1 X0 big)
  refine ⟨j, ?_, le⟩
  rwa [Finset.sum_product] at hj

omit [Fintype κ] in
/-- The chances of all levels for one pattern add up to the chance of the pattern. -/
theorem bare_norm {ι : Type*} [Fintype ι] (w : OrthonormalBasis ι ℂ W) (v : Field κ W) (n : κ →₀ ℕ) : ∑ i, ‖⟪bare w (n, i), v⟫_ℂ‖ ^ 2 = ‖v n‖ ^ 2 := by
  simp only [bare_inner]
  exact w.sum_sq_norm_inner_right _

/-- The mean energy of a state before the interaction is added, for the interaction cut off at `M` quanta. -/
theorem low_cut (pos : ∀ k, 0 < f k) (A : κ → W →L[ℂ] W) {M : ℕ} (M0 : M ≠ 0) {ε C L T : ℝ} (e0 : 0 < ε) (e1 : ε < 1) (C0 : 0 ≤ C) {Φ : Field κ W} (one : ‖Φ‖ = 1) (hT : HasSum (fun n => energy f n * ‖Φ n‖ ^ 2) T) (near : |T - (L - (⟪Φ, cut A M Φ⟫_ℂ).re)| ≤ C) : (1 - part (Fintype.card κ) ε) * (L - (⟪Φ, cut A M Φ⟫_ℂ).re) ≤ L + shift f A C ε := by
  have η0 := part_pos (Fintype.card κ) e0
  have k := (abs_le.mp (cut_low pos A M0 one hT η0)).1
  have n2 := mul_le_mul_of_nonneg_left (abs_le.mp near).2 η0.le
  have n3 := mul_le_mul_of_nonneg_right (part_le (Fintype.card κ) e1) C0
  rw [shift]
  linarith

omit [CompleteSpace W] in
theorem shift_nonneg (pos : ∀ k, 0 < f k) (A : κ → W →L[ℂ] W) {C ε : ℝ} (C0 : 0 ≤ C) (e0 : 0 < ε) : 0 ≤ shift f A C ε :=
  add_nonneg C0 (div_nonneg (Finset.sum_nonneg fun k _ => div_nonneg (sq_nonneg _) (pos k).le) (part_pos _ e0).le)

/-- **A state that never changes with many quanta in all waves, for the interaction cut off at `M` quanta.** There are `d` waves with any frequencies `f k > 0`. The matter has finitely many levels and the energy `h`. The interaction is any one, given by the operators `A k` for single quanta. Take `0 < ε < 1` and any energy `X` from `enough f A ‖h‖ ε` on. Then for every `M` there is a state of length one with the sharp energy `L` in which

* with a chance of more than `1 - ε` every wave has at least `⌊ε X / (8 d f k)⌋` and at most `⌊X log (8 d / ε) / f k⌋` quanta, for all waves at once,
* `L` is at most `top d ε X = 2 X (d + log (16 / ε))`,
* the mean energy `T` of the waves is at most `2 * top d ε X`, and at most twice the energy `L` and a number that does not depend on `X` or `M`. -/
theorem cut_state [FiniteDimensional ℂ W] [Nontrivial W] (pos : ∀ k, 0 < f k) (cont : ∀ w, Continuous fun t => R t w) (group : ∀ s t w, R (s + t) w = R s (R t w)) (hh : ∀ w t, HasDerivAt (fun t => (R t).symm w) (Complex.I • (R t).symm (h w)) t) (A : κ → W →L[ℂ] W) {ε X : ℝ} (e0 : 0 < ε) (e1 : ε < 1) (X0 : 0 < X) (big : enough f A ‖h‖ ε ≤ X) {M : ℕ} (M0 : M ≠ 0) [DecidableEq κ] :
    ∃ (L : ℝ) (Φ : Field κ W), ‖Φ‖ = 1 ∧ (∀ n, ((L - energy f n : ℝ) : ℂ) • Φ n - h (Φ n) = cut A M Φ n) ∧ 1 - ε < ∑ n ∈ range (least f X (8 / ε)) (most f X (8 / ε)), ‖Φ n‖ ^ 2 ∧ L ≤ top (Fintype.card κ) ε X ∧ ∃ T, T ≤ 2 * top (Fintype.card κ) ε X ∧ T ≤ 2 * (L + (shift f A ‖h‖ ε + ‖h‖)) ∧ HasSum (fun n => energy f n * ‖Φ n‖ ^ 2) T := by
  obtain ⟨w, c, hw⟩ := levels cont group
  obtain ⟨U, hU, -, -⟩ := Lawstands.true_law (f := f) cont (fun k => ((√(M : ℝ) : ℝ) : ℂ) • adjoint (A k)) (fun _ => M) Finset.univ
  change Evolves (law f R) U fun _ => cut A M at hU
  obtain ⟨J, e, L, full, rest⟩ := exact cont group (Allstrong.is_box pos) hU
  have hc : ∀ i, |c i| ≤ ‖h‖ := fun i => level_le hh (w.orthonormal.1 i) (hw i)
  have D0 := shift_nonneg pos A (norm_nonneg h) e0
  obtain ⟨rows, cols, into, back⟩ := tied (free_full (κ := κ) w) full (hU.sym 0) (E := fun x => energy f x.1 + c x.2) (L := L) (fun x j => Inquanta.weighs hU (bare_turns hw x) (rest j)) fun x => cut_none A M0 _ _
  have mean := fun j => mean_parts w hc (full.ortho.1 j) (back j)
  have low := fun j => (mean j).elim fun T hT => low_cut pos A M0 e0 e1 (norm_nonneg h) (full.ortho.1 j) hT.1 hT.2
  have : Nonempty (Fin (Module.finrank ℂ W)) := ⟨⟨0, Module.finrank_pos⟩⟩
  obtain ⟨j, hj, le⟩ := chosen pos hc (norm_nonneg h) D0 e0 e1 X0 big (fun _ _ => sq_nonneg _) rows cols into back low
  obtain ⟨T, hT, near⟩ := mean j
  have T0 : 0 ≤ T := hT.nonneg fun n => mul_nonneg ((energy_sum f n).symm ▸ Finset.sum_nonneg fun k _ => mul_nonneg (Nat.cast_nonneg _) (pos k).le) (sq_nonneg _)
  have fin := ends (part_pos _ e0).le (part_le _ e1) T0 (low j) near (small_shift D0 (norm_nonneg h) e0 e1 big) (top_low _ e0 e1 X0.le) le
  rw [Finset.sum_congr rfl fun n _ => bare_norm w (e j) n] at hj
  exact ⟨L j, e j, full.ortho.1 j, Mattermoves.balance hU hh (rest j), hj, le, T, fin.1, fin.2, hT⟩

#print axioms part_pos
#print axioms part_le
#print axioms part_pow
#print axioms exp_near
#print axioms log_one
#print axioms two_pow
#print axioms numbers
#print axioms fits
#print axioms top_low
#print axioms small_shift
#print axioms ends
#print axioms level_le
#print axioms mean_parts
#print axioms tied
#print axioms chosen
#print axioms bare_norm
#print axioms low_cut
#print axioms shift_nonneg
#print axioms cut_state
end Cutstates
