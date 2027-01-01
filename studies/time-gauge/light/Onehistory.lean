import Wavecourse
import Mustturn
import Coursetime
import Lawmoves

/- **The marks of a wave show one single history.** A wave of light and matter are in one state with one exact energy. The wave is asked for its mark on the dial of `Wavedial`, with exclusive answers. **Then all marks have the same chance, and the states of the matter at the marks are the moments of one solution of Schrödinger's equation in a classical wave** (`history`, `chances`). The error is at most a constant times `1 / N + 1 / J ^ 2` for each round, at every single mark and not only on the average. `N` is the number of quanta and `2 J` the number of marks. The reason is the one exact energy: with it the number of quanta is nearly sharp (`Nearnumber`), so nearly the whole state lies on the `2 J` numbers of the dial. -/
namespace Onehistory
open ContinuousLinearMap Nearnumber Wavedial Wavecourse Mustturn
open OneTime (turn turn_norm)
open Bodycourse Drifting

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

/-- If the matter couples by one quantity `d`, the force is that of a wave that goes up and down. -/
theorem force_cos {d : W →L[ℂ] W} (sym : adjoint d = d) (N g θ : ℝ) : force N ((g : ℂ) • d) θ = ((2 * (g * √N) * Real.cos θ : ℝ) : ℂ) • d := by
  have e : turn θ + turn (-θ) = ((2 * Real.cos θ : ℝ) : ℂ) := by
    rw [turn, turn]
    push_cast
    rw [Complex.two_cos]
  rw [force, LinearIsometryEquiv.map_smulₛₗ, sym, Complex.conj_ofReal, ← add_smul, e, smul_smul, smul_smul]
  push_cast
  ring_nf

/-- **Schrödinger's equation has a solution for every start, and it keeps the length.** -/
theorem solution {h d : W →L[ℂ] W} (self : adjoint h = h) (sym : adjoint d = d) (f σ : ℝ) : ∃ M : ℝ → W ≃ₗᵢ[ℂ] W, Inlight.Evolves (fun _ => LinearIsometryEquiv.refl ℂ W) M (total h d f σ) ∧ ∀ v, M 0 v = v ∧ Solves h d f σ fun t => M t v := by
  have s : ∀ t, adjoint (total h d f σ t) = total h d f σ t := fun t => by rw [total, map_add, self, LinearIsometryEquiv.map_smulₛₗ, sym, Complex.conj_ofReal]
  obtain ⟨M, hM⟩ := Lawstands.exists_law (U₀ := fun _ => LinearIsometryEquiv.refl ℂ W) (fun _ => continuous_const) s fun x => by
    simp only [total, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply]
    fun_prop
  exact ⟨M, hM, fun v => ⟨hM.start v, fun t => hM.moves v t⟩⟩

omit [CompleteSpace W] in
theorem view_size {N C S : ℝ} {φ : ℕ → W} (near : Near N C φ) (C0 : 0 ≤ C) {J : ℕ} (hS : ∑ n ∈ block N J, (away N n ^ 2)⁻¹ ≤ S) (θ : ℝ) : ‖view N J φ θ‖ ≤ C * S := by
  refine (norm_sum_le_of_le _ (n := fun n => C * (away N n ^ 2)⁻¹) fun n _ => ?_).trans ?_
  · rw [norm_smul, turn_norm, one_mul]
    exact (near.at_most n).2.1
  · rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hS C0

/-- **One history.** The state at every angle of the dial follows one solution of Schrödinger's equation. -/
theorem history {f E N g r : ℝ} {h d : W →L[ℂ] W} {φ : ℕ → W} (self : adjoint h = h) (sym : adjoint d = d) (s : Still f h ((g : ℂ) • d) E φ) {J : ℕ} (small : ∀ θ, ‖rest N J ((g : ℂ) • d) φ θ‖ ≤ r) :
    ∃ ψ : ℝ → W, ψ 0 = view N J φ 0 ∧ (∀ t, ‖ψ t‖ = ‖ψ 0‖) ∧ Solves h d f (g * √N) ψ ∧ ∀ t, 0 ≤ t → ‖turn (-E * t) • view N J φ (f * t) - ψ t‖ ≤ r * t := by
  obtain ⟨M, hM, sol⟩ := solution self sym f (g * √N)
  refine ⟨fun t => M t (view N J φ 0), (sol _).1, fun t => by rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map], (sol _).2, fun t t0 => ?_⟩
  have cont : Continuous fun t => turn (-E * t) • rest N J ((g : ℂ) • d) φ (f * t) := by
    unfold rest pushed force view turn
    fun_prop
  have k := Coursetime.slip hM (fun _ => rfl) (y := fun t => turn (-E * t) • view N J φ (f * t)) (ρ := fun t => turn (-E * t) • rest N J ((g : ℂ) • d) φ (f * t)) (fun t => by
    have m := view_moves s N J t
    rw [force_cos sym] at m
    exact m) t0 (cont.norm.intervalIntegrable _ _)
  simp only [mul_zero, turn_zero, one_smul] at k
  refine k.trans ?_
  have b := intervalIntegral.integral_mono_on t0 (cont.norm.intervalIntegrable (μ := MeasureTheory.volume) _ _) (intervalIntegrable_const (c := r)) fun u _ => by
    rw [norm_smul, turn_norm, one_mul]
    exact small _
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm] at b
  exact b

/-- **Hardly any chance is left for other numbers of quanta.** -/
theorem nearly_all {f E N C S : ℝ} {h A : W →L[ℂ] W} {φ : ℕ → W} (s : Still f h A E φ) (near : Near N C φ) (N0 : 0 ≤ N) {J : ℕ} (J2 : 2 ≤ J) (le : (J : ℝ) ≤ N) (hS : ∀ T : Finset ℕ, ∑ n ∈ T, (away N n ^ 2)⁻¹ ≤ S) : 1 - 4 * C ^ 2 * S * (1 / (J : ℝ) ^ 2) ≤ ∑ n ∈ block N J, ‖φ n‖ ^ 2 := by
  classical
  have j : (0 : ℝ) < J := by positivity
  rw [sub_le_iff_le_add]
  refine hasSum_le_of_sum_le s.one fun T => ?_
  have out : ∑ n ∈ T \ block N J, ‖φ n‖ ^ 2 ≤ 4 * C ^ 2 * S * (1 / (J : ℝ) ^ 2) := by
    refine (Finset.sum_le_sum fun n hn => ?_).trans ((Finset.mul_sum _ _ (4 * C ^ 2 * (1 / (J : ℝ) ^ 2))).symm.le.trans ((mul_le_mul_of_nonneg_left (hS (T \ block N J)) (by positivity)).trans (le_of_eq (by ring))))
    have f1 := (far N0 J2 le).2.2.2.2 n (Finset.mem_sdiff.mp hn).2
    have a := pow_le_pow_left₀ (norm_nonneg _) (near.at_most n).2.1 2
    have b : (away N n ^ 2)⁻¹ ≤ 4 * (1 / (J : ℝ) ^ 2) := by
      refine (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) f1 2)).trans (le_of_eq ?_)
      field_simp
      norm_num
    have c := mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ C ^ 2 * (away N n ^ 2)⁻¹)
    refine a.trans (le_trans (le_of_eq ?_) (c.trans (le_of_eq ?_))) <;> ring
  calc ∑ n ∈ T, ‖φ n‖ ^ 2 ≤ ∑ n ∈ block N J ∪ T \ block N J, ‖φ n‖ ^ 2 := Finset.sum_le_sum_of_subset_of_nonneg (by intro n hn; simp [hn]) fun _ _ _ => sq_nonneg _
    _ = ∑ n ∈ block N J, ‖φ n‖ ^ 2 + ∑ n ∈ T \ block N J, ‖φ n‖ ^ 2 := Finset.sum_union Finset.disjoint_sdiff
    _ ≤ _ := by linarith

omit [CompleteSpace W] in
theorem left_size {J : ℕ} (J0 : J ≠ 0) (N : ℝ) (φ : ℕ → W) (b : ℕ) : 2 * J * ‖left N J φ b‖ ^ 2 = ‖view N J φ (b * (Real.pi / J))‖ ^ 2 := by
  have j : (0 : ℝ) < 2 * J := by positivity
  rw [left_view, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow, inv_pow, Real.sq_sqrt j.le, ← mul_assoc, mul_inv_cancel₀ j.ne', one_mul]

omit [CompleteSpace W] in
/-- **All marks have the same chance**, if all states on the dial have nearly the same length. -/
theorem chances {N V e q : ℝ} {φ : ℕ → W} {J : ℕ} (J0 : J ≠ 0) (v : ∀ θ, ‖view N J φ θ‖ ≤ V) (len : ∀ b : ℕ, b < 2 * J → |‖view N J φ (b * (Real.pi / J))‖ - ‖view N J φ 0‖| ≤ e) (low : 1 - q ≤ ∑ n ∈ block N J, ‖φ n‖ ^ 2) (high : ∑ n ∈ block N J, ‖φ n‖ ^ 2 ≤ 1) {b : ℕ} (hb : b < 2 * J) : |2 * J * ‖left N J φ b‖ ^ 2 - 1| ≤ 4 * V * e + q := by
  have j : (0 : ℝ) < 2 * J := by positivity
  have sq : ∀ b : ℕ, b < 2 * J → |2 * J * ‖left N J φ b‖ ^ 2 - ‖view N J φ 0‖ ^ 2| ≤ 2 * V * e := fun b hb => by
    rw [left_size J0, sq_sub_sq, abs_mul, abs_of_nonneg (by positivity)]
    have a := v (b * (Real.pi / J))
    have a' := v 0
    exact mul_le_mul (by linarith) (len b hb) (abs_nonneg _) (by linarith [norm_nonneg (view N J φ 0)])
  have mean : |∑ n ∈ block N J, ‖φ n‖ ^ 2 - ‖view N J φ 0‖ ^ 2| ≤ 2 * V * e := by
    have k : 2 * J * (∑ n ∈ block N J, ‖φ n‖ ^ 2 - ‖view N J φ 0‖ ^ 2) = ∑ b ∈ Finset.range (2 * J), (2 * J * ‖left N J φ b‖ ^ 2 - ‖view N J φ 0‖ ^ 2) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, whole J0, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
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

#print axioms force_cos
#print axioms solution
#print axioms view_size
#print axioms history
#print axioms nearly_all
#print axioms left_size
#print axioms chances
end Onehistory
