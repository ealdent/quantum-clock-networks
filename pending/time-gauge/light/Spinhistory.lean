import Spincourse
import Exactmarks

/- **The angle marks of a turning body show one history for each direction of turning.** Matter and a turning body are in one state with one exact energy. The body is asked for its direction and for its angle, with exclusive answers. Let `p` be the chance for the forward direction (`share`). Then the marks of this direction all have nearly the same chance, and the states of the matter at them are the moments of one solution of Schrödinger's equation (`Shows`, `shows`). If the matter must change in such a force, then it changes from mark to mark by at least a fixed part of `p` (`changes`). The two directions together have nearly the chance one (`both`). -/
namespace Spinhistory
open ContinuousLinearMap Nearnumber Wavedial Wavecourse Mustturn Spinnumber Spincourse Onehistory
open OneTime (turn turn_norm)
open Bodycourse Drifting Onedipole

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- The same state with the two directions of turning exchanged. -/
def mirror (φ : ℤ → W) (n : ℤ) : W := φ (-n)

/-- The chance that the angular momentum is one of the `2 J` numbers around `N`. -/
noncomputable def share (N J : ℕ) (φ : ℕ → W) : ℝ := ∑ n ∈ block N J, ‖φ n‖ ^ 2

/-- **The marks tell the time of the matter.** `p` is the chance of all `2 J` marks together.
* `even`: every mark has the chance `p / (2 J)`, up to the share `δ`.
* `one`: there is one solution `ψ` of Schrödinger's equation with a force that turns with the frequency `f`. The matter that is left at the mark `b`, times `√(2 J)` and up to the turning of its phase, is `ψ` at the time `b π / (J f)`. The error is at most `δ` for each round. -/
structure Shows (f : ℝ) (h d : W →L[ℂ] W) (N J : ℕ) (w : ℝ) (φ : ℕ → W) (p δ : ℝ) : Prop where
  even : ∀ b < 2 * J, |2 * J * ‖left N J φ b‖ ^ 2 - p| ≤ δ
  one : ∃ ψ : ℝ → W, Solves h d f 1 ψ ∧ ∀ b : ℕ, ‖turn (-w * (b * (Real.pi / (J * f)))) • (√(2 * J) : ℂ) • left N J φ b - ψ (b * (Real.pi / (J * f)))‖ ≤ δ * (b / (2 * J))

/-- All marks have the same chance, if all states on the dial have nearly the same length. -/
theorem even_share {N : ℕ} {V r : ℝ} {φ : ℕ → W} {J : ℕ} (J0 : J ≠ 0) (v : ∀ θ, ‖view N J φ θ‖ ≤ V) (len : ∀ b : ℕ, b < 2 * J → |‖view N J φ (b * (Real.pi / J))‖ - ‖view N J φ 0‖| ≤ r) {b : ℕ} (hb : b < 2 * J) : |2 * J * ‖left N J φ b‖ ^ 2 - share N J φ| ≤ 4 * V * r := by
  have j : (0 : ℝ) < 2 * J := by positivity
  have sq : ∀ b : ℕ, b < 2 * J → |2 * J * ‖left N J φ b‖ ^ 2 - ‖view N J φ 0‖ ^ 2| ≤ 2 * V * r := fun b hb => by
    rw [left_size J0, sq_sub_sq, abs_mul, abs_of_nonneg (by positivity)]
    have a := v (b * (Real.pi / J))
    have a' := v 0
    exact mul_le_mul (by linarith) (len b hb) (abs_nonneg _) (by linarith [norm_nonneg (view N J φ 0)])
  have mean : |share N J φ - ‖view N J φ 0‖ ^ 2| ≤ 2 * V * r := by
    have k : 2 * J * (share N J φ - ‖view N J φ 0‖ ^ 2) = ∑ b ∈ Finset.range (2 * J), (2 * J * ‖left N J φ b‖ ^ 2 - ‖view N J φ 0‖ ^ 2) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, whole J0, Finset.sum_const, Finset.card_range, nsmul_eq_mul, share]
      push_cast
      ring
    have l := (Finset.abs_sum_le_sum_abs (fun b : ℕ => 2 * J * ‖left N J φ b‖ ^ 2 - ‖view N J φ 0‖ ^ 2) (Finset.range (2 * J))).trans (Finset.sum_le_sum fun b hb => sq b (Finset.mem_range.mp hb))
    rw [← k, abs_mul, abs_of_pos j, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at l
    push_cast at l
    exact le_of_mul_le_mul_left l j
  have u := abs_le.mp (sq b hb)
  have w := abs_le.mp mean
  rw [abs_le]
  constructor <;> linarith [u.1, u.2, w.1, w.2]

/-- **One history for one direction.** What the marks show follows one solution `ψ` of Schrödinger's equation, with an error that grows at most at the rate `r`. -/
structure Follows (f : ℝ) (h d : W →L[ℂ] W) (N J : ℕ) (w r : ℝ) (φ : ℕ → W) (ψ : ℝ → W) : Prop where
  start : ψ 0 = view N J φ 0
  len : ∀ t, ‖ψ t‖ = ‖ψ 0‖
  sol : Solves h d f 1 ψ
  close : ∀ t, 0 ≤ t → ‖turn (-w * t) • view N J φ (f * t) - ψ t‖ ≤ r * t

theorem shows {f w r V : ℝ} {h d : W →L[ℂ] W} {N J : ℕ} {φ : ℕ → W} {ψ : ℝ → W} (F : Follows f h d N J w r φ ψ) (f0 : 0 < f) (J0 : J ≠ 0) (r0 : 0 ≤ r) (V0 : 0 ≤ V) (v : ∀ θ, ‖view N J φ θ‖ ≤ V) :
    Shows f h d N J w φ (share N J φ) ((1 + 4 * V) * (2 * Real.pi / f) * r) := by
  have j : (0 : ℝ) < J := by positivity
  set P := 2 * Real.pi / f with hP
  have P0 : 0 < P := by positivity
  have moment : ∀ b : ℕ, f * (b * (Real.pi / (J * f))) = b * (Real.pi / J) := fun b => by field_simp
  have time : ∀ b : ℕ, (b : ℝ) * (Real.pi / (J * f)) = P * (b / (2 * J)) := fun b => by rw [hP]; field_simp
  have at_mark : ∀ b : ℕ, ‖turn (-w * (b * (Real.pi / (J * f)))) • view N J φ (b * (Real.pi / J)) - ψ (b * (Real.pi / (J * f)))‖ ≤ P * r * (b / (2 * J)) := fun b => by
    have k := F.close (b * (Real.pi / (J * f))) (by positivity)
    rw [moment] at k
    refine k.trans (le_of_eq ?_)
    rw [time]
    ring
  have x1 : 0 ≤ P * r := by positivity
  have x2 : 0 ≤ V * (P * r) := by positivity
  refine ⟨fun b hb => ?_, ψ, F.sol, fun b => ?_⟩
  · refine (even_share J0 v (r := P * r) (fun b hb => ?_) hb).trans (by linarith)
    have k := (abs_norm_sub_norm_le _ _).trans (at_mark b)
    rw [norm_smul, turn_norm, one_mul, F.len, F.start] at k
    refine k.trans (mul_le_of_le_one_right x1 ((div_le_one (by positivity)).mpr ?_))
    exact_mod_cast hb.le
  · rw [Exactmarks.scaled J0]
    refine (at_mark b).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

variable [CompleteSpace W]

/-- **The marks of one direction follow one solution of Schrödinger's equation.** -/
theorem follows {e : ℤ → ℝ} {f c E r : ℝ} {h d : W →L[ℂ] W} {φ : ℤ → W} (self : adjoint h = h) (sym : adjoint d = d) {N J : ℕ} (rule : ∀ n ∈ block N J, ((E - e n : ℝ) : ℂ) • φ n = acted h d φ n) (small : ∀ θ, ‖slack e d f c N J φ θ‖ ≤ r) :
    ∃ ψ : ℝ → W, Follows f h d N J (E - c + f * N) r (ahead φ) ψ := by
  obtain ⟨M, hM, sol⟩ := solution self sym f 1
  refine ⟨fun t => M t (view N J (ahead φ) 0), (sol _).1, fun t => by rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map], (sol _).2, fun t t0 => ?_⟩
  set w := E - c + f * N with hw
  have cont : Continuous fun t => turn (-w * t) • slack e d f c N J φ (f * t) := by
    unfold slack edge turn
    fun_prop
  have k := Coursetime.slip hM (fun _ => rfl) (y := fun t => turn (-w * t) • view N J (ahead φ) (f * t)) (ρ := fun t => turn (-w * t) • slack e d f c N J φ (f * t)) (fun t => angle_moves N J rule t) t0 (cont.norm.intervalIntegrable _ _)
  simp only [mul_zero, turn_zero, one_smul] at k
  refine k.trans ?_
  have b := intervalIntegral.integral_mono_on t0 (cont.norm.intervalIntegrable (μ := MeasureTheory.volume) _ _) (intervalIntegrable_const (c := r)) fun u _ => by
    rw [norm_smul, turn_norm, one_mul]
    exact small _
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm] at b
  exact b

/-- **The matter changes from mark to mark.** `y` is the constant of `Mustturn.must_turn`. -/
theorem changes {f w r V G y : ℝ} {h d : W →L[ℂ] W} (self : adjoint h = h) (sym : adjoint d = d) {N J : ℕ} {φ : ℕ → W} {ψ : ℝ → W} (F : Follows f h d N J w r φ ψ) (f0 : 0 < f) (J0 : J ≠ 0) (r0 : 0 ≤ r) (V0 : 0 ≤ V) (hG : ‖d‖ ≤ G) (v : ∀ θ, ‖view N J φ θ‖ ≤ V) (y0 : 0 ≤ y)
    (must : ∀ (ψ : ℝ → W) (z : ℝ), Solves h d f 1 ψ → (∀ t, 0 ≤ t → t ≤ 2 * Real.pi / f → ‖own (ψ t) - own (ψ 0)‖ ≤ z) → y * ‖ψ 0‖ ^ 2 ≤ z) :
    ∃ b < 2 * J, y * share N J φ ≤ 2 * J * ‖own (left N J φ b) - own (left N J φ 0)‖ + (y * ((1 + 4 * V) * (2 * Real.pi / f) * r) + 2 * V * (2 * Real.pi / f) * r + 2 * (‖h‖ + 2 * G) * V ^ 2 * (Real.pi / f) * (1 / J)) := by
  have j : (0 : ℝ) < J := by positivity
  have G0 : 0 ≤ G := (norm_nonneg d).trans hG
  have tells := shows F f0 J0 r0 V0 v
  set P := 2 * Real.pi / f with hP
  have P0 : 0 < P := by positivity
  set L := 2 * (‖h‖ + 2 * G) * V ^ 2 with hL
  have L0 : 0 ≤ L := by positivity
  obtain ⟨b₀, hb₀, top⟩ := Finset.exists_max_image (Finset.range (2 * J)) (fun b => 2 * J * ‖own (left N J φ b) - own (left N J φ 0)‖) ⟨0, Finset.mem_range.mpr (by omega)⟩
  refine ⟨b₀, Finset.mem_range.mp hb₀, ?_⟩
  set m := 2 * J * ‖own (left N J φ b₀) - own (left N J φ 0)‖ with hm
  have m0 : 0 ≤ m := by positivity
  have marks : ∀ b ≤ 2 * J, ‖own (view N J φ (b * (Real.pi / J))) - own (view N J φ 0)‖ ≤ m := fun b hb => by
    rcases hb.lt_or_eq with lt | rfl
    · have k := Exactmarks.own_scaled J0 N φ b 0
      rw [Nat.cast_zero, zero_mul] at k
      rw [← k]
      exact top b (Finset.mem_range.mpr lt)
    · have e : view N J φ ((2 * J : ℕ) * (Real.pi / J)) = view N J φ 0 := by
        unfold view
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [mul_zero, turn_zero, ← turn_round n]
        congr 2
        push_cast
        field_simp
      rw [e, sub_self, norm_zero]
      exact m0
  have vψ : ∀ t, ‖ψ t‖ ≤ V := fun t => by rw [F.len, F.start]; exact v 0
  have hG' : |(1 : ℝ)| * ‖d‖ ≤ G := by rw [abs_one, one_mul]; exact hG
  have lip : ∀ u t, ‖own (ψ t) - own (ψ u)‖ ≤ L * |t - u| := fun u t => by
    have k := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (C := L) (fun t _ => (own_rate self sym F.sol t).hasDerivWithinAt) (fun t _ => ?_) (Set.mem_univ u) (Set.mem_univ t)
    · rwa [Real.norm_eq_abs] at k
    · rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
      refine (acts_small _ _).trans ?_
      have a := total_size (le_refl ‖h‖) hG' f t
      have b := (own_small (ψ t)).trans (pow_le_pow_left₀ (norm_nonneg _) (vψ t) 2)
      have := mul_le_mul a b (norm_nonneg _) (by positivity)
      rw [hL]
      linarith
  have still : ∀ t, 0 ≤ t → t ≤ P → ‖own (ψ t) - own (ψ 0)‖ ≤ m + 2 * V * P * r + L * (Real.pi / f) * (1 / J) := fun t t0 tP => by
    set b := ⌊t / (Real.pi / (J * f))⌋₊ with hb
    have τ0 : 0 < Real.pi / (J * f) := by positivity
    have b1 : (b : ℝ) * (Real.pi / (J * f)) ≤ t := (le_div_iff₀ τ0).mp (Nat.floor_le (by positivity))
    have b2 : t < (b + 1) * (Real.pi / (J * f)) := (div_lt_iff₀ τ0).mp (Nat.lt_floor_add_one _)
    have bJ : b ≤ 2 * J := by
      refine Nat.floor_le_of_le ?_
      rw [div_le_iff₀ τ0]
      refine tP.trans (le_of_eq ?_)
      rw [hP]
      push_cast
      field_simp
    have a := lip (b * (Real.pi / (J * f))) t
    rw [abs_of_nonneg (by linarith)] at a
    have a' : L * (t - b * (Real.pi / (J * f))) ≤ L * (Real.pi / f) * (1 / J) := by
      refine (mul_le_mul_of_nonneg_left (by linarith : t - b * (Real.pi / (J * f)) ≤ Real.pi / (J * f)) L0).trans (le_of_eq ?_)
      field_simp
    have k := F.close (b * (Real.pi / (J * f))) (by positivity)
    rw [show f * (b * (Real.pi / (J * f))) = b * (Real.pi / J) by field_simp] at k
    have k' := k.trans (mul_le_mul_of_nonneg_left (b1.trans tP) r0)
    have o := Lawmoves.own_near (turn (-w * (b * (Real.pi / (J * f)))) • view N J φ (b * (Real.pi / J))) (ψ (b * (Real.pi / (J * f))))
    rw [own_turn (turn_norm _), norm_smul, turn_norm, one_mul] at o
    have o' := o.trans (mul_le_mul (add_le_add (v _) (vψ _)) k' (norm_nonneg _) (by positivity))
    rw [norm_sub_rev] at o'
    have z := marks b bJ
    rw [← F.start] at z
    have e : own (ψ t) - own (ψ 0) = (own (ψ t) - own (ψ (b * (Real.pi / (J * f))))) + (own (ψ (b * (Real.pi / (J * f)))) - own (view N J φ (b * (Real.pi / J)))) + (own (view N J φ (b * (Real.pi / J))) - own (ψ 0)) := by abel
    rw [e]
    refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
    have : (V + V) * (r * P) = 2 * V * P * r := by ring
    linarith
  have k := must ψ _ F.sol still
  have long := (abs_le.mp (tells.even 0 (by omega))).1
  rw [left_size J0, Nat.cast_zero, zero_mul, ← F.start] at long
  have := mul_le_mul_of_nonneg_left (by linarith : share N J φ ≤ ‖ψ 0‖ ^ 2 + (1 + 4 * V) * P * r) y0
  linarith

omit [CompleteSpace W] in
/-- **The two directions together have nearly the chance one**, and they exclude each other. -/
theorem both {e : ℤ → ℝ} {E C S : ℝ} {h d : W →L[ℂ] W} {φ : ℤ → W} (s : Quiet e h d E φ) {N J : ℕ} (sharp : Sharp N C φ) (J2 : 2 ≤ J) (le : J < N) (hS : ∀ T : Finset ℤ, ∑ n ∈ T, (off N n ^ 2)⁻¹ ≤ S) :
    1 - 4 * C ^ 2 * S * (1 / (J : ℝ) ^ 2) ≤ share N J (ahead φ) + share N J (ahead (mirror φ)) ∧ share N J (ahead φ) + share N J (ahead (mirror φ)) ≤ 1 := by
  classical
  have j : (0 : ℝ) < J := by positivity
  set A := (block (N : ℝ) J).image (fun n : ℕ => (n : ℤ)) with hA
  set B := (block (N : ℝ) J).image (fun n : ℕ => -(n : ℤ)) with hB
  have sA : ∑ n ∈ A, ‖φ n‖ ^ 2 = share N J (ahead φ) := Finset.sum_image fun a _ b _ e => by exact_mod_cast e
  have sB : ∑ n ∈ B, ‖φ n‖ ^ 2 = share N J (ahead (mirror φ)) := Finset.sum_image fun a _ b _ e => by exact_mod_cast neg_injective e
  have apart : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro n ha hb
    rw [hA, Finset.mem_image] at ha
    rw [hB, Finset.mem_image] at hb
    obtain ⟨a, ha, rfl⟩ := ha
    obtain ⟨b, hb, e⟩ := hb
    rw [block_nat, Finset.mem_Ico] at ha hb
    omega
  have sAB : ∑ n ∈ A ∪ B, ‖φ n‖ ^ 2 = share N J (ahead φ) + share N J (ahead (mirror φ)) := by rw [Finset.sum_union apart, sA, sB]
  refine ⟨?_, by rw [← sAB]; exact sum_le_hasSum _ (fun _ _ => sq_nonneg _) s.one⟩
  rw [sub_le_iff_le_add, ← sAB]
  refine hasSum_le_of_sum_le s.one fun T => ?_
  have out : ∑ n ∈ T \ (A ∪ B), ‖φ n‖ ^ 2 ≤ 4 * C ^ 2 * S * (1 / (J : ℝ) ^ 2) := by
    refine (Finset.sum_le_sum fun n hn => ?_).trans ((Finset.mul_sum _ _ (4 * C ^ 2 * (1 / (J : ℝ) ^ 2))).symm.le.trans ((mul_le_mul_of_nonneg_left (hS (T \ (A ∪ B))) (by positivity)).trans (le_of_eq (by ring))))
    have no := (Finset.mem_sdiff.mp hn).2
    rw [Finset.mem_union, not_or] at no
    have no' : n.natAbs ∉ block (N : ℝ) J := fun yes => by
      rcases Int.natAbs_eq n with h | h
      · exact no.1 (Finset.mem_image.mpr ⟨_, yes, h.symm⟩)
      · exact no.2 (Finset.mem_image.mpr ⟨_, yes, h.symm⟩)
    have f1 := (far (Nat.cast_nonneg N) J2 (by exact_mod_cast le.le : (J : ℝ) ≤ N)).2.2.2.2 _ no'
    have same : away N n.natAbs = off N n := by
      rw [← off_nat]
      rcases Int.natAbs_eq n with h | h
      · rw [← h]
      · rw [← off_neg, ← h]
    rw [same] at f1
    have a := pow_le_pow_left₀ (norm_nonneg _) (sharp.at_most n).2 2
    have b : (off N n ^ 2)⁻¹ ≤ 4 * (1 / (J : ℝ) ^ 2) := by
      refine (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) f1 2)).trans (le_of_eq ?_)
      field_simp
      norm_num
    have c := mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ C ^ 2 * (off N n ^ 2)⁻¹)
    refine a.trans (le_trans (le_of_eq ?_) (c.trans (le_of_eq ?_))) <;> ring
  calc ∑ n ∈ T, ‖φ n‖ ^ 2 ≤ ∑ n ∈ (A ∪ B) ∪ T \ (A ∪ B), ‖φ n‖ ^ 2 := Finset.sum_le_sum_of_subset_of_nonneg (by intro n hn; simp only [Finset.mem_union, Finset.mem_sdiff]; tauto) fun _ _ _ => sq_nonneg _
    _ = ∑ n ∈ A ∪ B, ‖φ n‖ ^ 2 + ∑ n ∈ T \ (A ∪ B), ‖φ n‖ ^ 2 := Finset.sum_union Finset.disjoint_sdiff
    _ ≤ _ := by linarith

#print axioms even_share
#print axioms shows
#print axioms follows
#print axioms changes
#print axioms both
end Spinhistory
