import Coursefixes
import Wavecourse

/- **A second law for the same unchanging state, seen on the dial of the wave.** The state of matter and one wave of true light has one exact energy. `Second` says that it also obeys a second law, up to a rest. Subtract a multiple of the true law, so that the number of quanta drops out (`difference`). What is left acts on the matter at every angle of the dial as an energy and a force of a classical wave (`on_dial`). -/
namespace Seconddial
open ContinuousLinearMap Nearnumber Wavedial Wavecourse Mustturn Onehistory Levelscourse Coursefixes
open OneTime (turn turn_norm)

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- **A second law for the same state.** The wave has the frequency `f'`, the matter has the energy `h'` and the coupling `l d'`, and the whole has the energy `E'`. The law may fail by the rest `r`. The length of the rest in the whole state is at most `Δ`. -/
def Second (l f' E' : ℝ) (h' d' : W →L[ℂ] W) (φ : ℕ → W) (Δ : ℝ) : Prop :=
  ∃ r : ℕ → W, (∀ n : ℕ, ((E' - f' * n : ℝ) : ℂ) • φ n - h' (φ n) = (√(n : ℝ) : ℂ) • ((l : ℂ) • d') (φ (n - 1)) + (√((n : ℝ) + 1) : ℂ) • ((l : ℂ) • d') (φ (n + 1)) + r n) ∧ ∀ B : Finset ℕ, ∑ n ∈ B, ‖r n‖ ^ 2 ≤ Δ ^ 2

theorem over_le (f t : ℝ) (v : W) (L : (W →L[ℂ] W) × (W →L[ℂ] W)) : ‖over f t v L‖ ≤ 3 * ‖L‖ * ‖v‖ := by
  have a := (L.1.le_opNorm v).trans (mul_le_mul_of_nonneg_right (norm_fst_le L) (norm_nonneg v))
  have b := (L.2.le_opNorm v).trans (mul_le_mul_of_nonneg_right (norm_snd_le L) (norm_nonneg v))
  have c : ‖((2 * Real.cos (f * t) : ℝ) : ℂ) • L.2 v‖ ≤ 2 * (‖L‖ * ‖v‖) := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_two]
    exact mul_le_mul (by linarith [Real.abs_cos_le_one (f * t)]) b (norm_nonneg _) zero_le_two
  refine (norm_add_le _ _).trans ((add_le_add a c).trans (le_of_eq ?_))
  ring

theorem over_sub (f t : ℝ) (v w : W) (L : (W →L[ℂ] W) × (W →L[ℂ] W)) : over f t (v - w) L = over f t v L - over f t w L := by
  rw [over, over, over, map_sub, map_sub, smul_sub]
  abel

theorem over_smul (f t : ℝ) (c : ℂ) (v : W) (L : (W →L[ℂ] W) × (W →L[ℂ] W)) : over f t (c • v) L = c • over f t v L := by
  rw [over, over, map_smul, map_smul, smul_add, smul_comm c]

/-- The rest of a second law on one block of numbers of quanta. -/
theorem rest_sum {r : ℕ → W} {Δ : ℝ} (Δ0 : 0 ≤ Δ) (hr : ∀ B : Finset ℕ, ∑ n ∈ B, ‖r n‖ ^ 2 ≤ Δ ^ 2) (N : ℝ) (J : ℕ) (θ : ℝ) : ‖∑ n ∈ block N J, turn (n * θ) • r n‖ ≤ 2 * J * Δ := by
  refine (norm_sum_le _ _).trans ?_
  have e : ∑ n ∈ block N J, ‖turn (n * θ) • r n‖ = ∑ n ∈ block N J, ‖r n‖ := Finset.sum_congr rfl fun n _ => by rw [norm_smul, turn_norm, one_mul]
  rw [e]
  have a : ∀ n ∈ block N J, ‖r n‖ ≤ Δ := fun n _ => by
    have := hr {n}
    rw [Finset.sum_singleton] at this
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) Δ0 two_ne_zero).mp this
  have c : ((block N J).card : ℝ) ≤ 2 * J := by
    have : (block N J).card ≤ 2 * J := by rw [block, Nat.card_Ico]; omega
    exact_mod_cast this
  have b := Finset.sum_le_card_nsmul _ _ _ a
  rw [nsmul_eq_mul] at b
  exact b.trans (mul_le_mul_of_nonneg_right c Δ0)

variable [CompleteSpace W]

/-- **The second law, seen on the dial of the wave.** -/
theorem on_dial {M D : W →L[ℂ] W} {l : ℝ} {φ r : ℕ → W} (sym : adjoint D = D) (rule : ∀ n : ℕ, M (φ n) + ((√(n : ℝ) : ℂ) • ((l : ℂ) • D) (φ (n - 1)) + (√((n : ℝ) + 1) : ℂ) • ((l : ℂ) • D) (φ (n + 1))) = -r n) (N : ℝ) (J : ℕ) (f t : ℝ) :
    over f t (view N J φ (f * t)) (M, ((l * √N : ℝ) : ℂ) • D) = -(∑ n ∈ block N J, turn (n * (f * t)) • r n) - rest N J ((l : ℂ) • D) φ (f * t) := by
  have adj : adjoint ((l : ℂ) • D) = (l : ℂ) • D := by rw [LinearIsometryEquiv.map_smulₛₗ, sym, Complex.conj_ofReal]
  have a : M (view N J φ (f * t)) + pushed N J ((l : ℂ) • D) φ (f * t) = -(∑ n ∈ block N J, turn (n * (f * t)) • r n) := by
    rw [view, pushed, map_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [adj, map_smul, ← smul_add, rule, smul_neg]
  rw [← a, rest, force_cos sym, over]
  simp only [ContinuousLinearMap.smul_apply, smul_smul]
  push_cast
  rw [show (2 : ℂ) * Complex.cos (f * t) * (l * √N) = 2 * (l * √N) * Complex.cos (f * t) by ring]
  abel

/-- **The difference of the two laws.** Subtract `f' / f` times the true law from the second law. Then the number of quanta drops out. -/
theorem difference {h d h' d' : W →L[ℂ] W} {l f E f' E' : ℝ} {φ r : ℕ → W} (sym : adjoint d = d) (f0 : f ≠ 0) (s : Still f h ((l : ℂ) • d) E φ)
    (rule : ∀ n : ℕ, ((E' - f' * n : ℝ) : ℂ) • φ n - h' (φ n) = (√(n : ℝ) : ℂ) • ((l : ℂ) • d') (φ (n - 1)) + (√((n : ℝ) + 1) : ℂ) • ((l : ℂ) • d') (φ (n + 1)) + r n) (n : ℕ) :
    (h' - ((f' / f : ℝ) : ℂ) • h - ((E' - f' / f * E : ℝ) : ℂ) • (1 : W →L[ℂ] W)) (φ n) + ((√(n : ℝ) : ℂ) • ((l : ℂ) • (d' - ((f' / f : ℝ) : ℂ) • d)) (φ (n - 1)) + (√((n : ℝ) + 1) : ℂ) • ((l : ℂ) • (d' - ((f' / f : ℝ) : ℂ) • d)) (φ (n + 1))) = -r n := by
  have uf : f' / f * f = f' := div_mul_cancel₀ _ f0
  generalize f' / f = u at uf ⊢
  subst uf
  have adj : adjoint ((l : ℂ) • d) = (l : ℂ) • d := by rw [LinearIsometryEquiv.map_smulₛₗ, sym, Complex.conj_ofReal]
  have a := rule n
  have b := s.rule n
  rw [adj] at b
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply] at a b ⊢
  generalize (√(n : ℝ) : ℂ) = x at a b ⊢
  generalize (√((n : ℝ) + 1) : ℂ) = y at a b ⊢
  have ha : h' (φ n) = ((E' - u * f * n : ℝ) : ℂ) • φ n - (x • (l : ℂ) • d' (φ (n - 1)) + y • (l : ℂ) • d' (φ (n + 1)) + r n) := by rw [← a]; abel
  have hb : h (φ n) = ((E - f * n : ℝ) : ℂ) • φ n - (x • (l : ℂ) • d (φ (n - 1)) + y • (l : ℂ) • d (φ (n + 1))) := by rw [← b]; abel
  rw [ha, hb]
  push_cast
  module

omit [CompleteSpace W] in
/-- **What the second law leaves over along the course.** The view of the state is close to the course `ψ`, and the rest of the wave is small. -/
theorem over_course {L : (W →L[ℂ] W) × (W →L[ℂ] W)} {v p : W} {c : ℂ} (c1 : ‖c‖ = 1) {f t x y : ℝ} (a : ‖over f t v L‖ ≤ x) (b : ‖c • v - p‖ ≤ y) : ‖over f t p L‖ ≤ x + 3 * ‖L‖ * y := by
  have e : over f t p L = c • over f t v L - over f t (c • v - p) L := by rw [over_sub, over_smul]; abel
  have k := (over_le f t (c • v - p) L).trans (mul_le_mul_of_nonneg_left b (by positivity))
  rw [e]
  refine (norm_sub_le _ _).trans (add_le_add ?_ k)
  rw [norm_smul, c1, one_mul]
  exact a

#print axioms over_le
#print axioms over_sub
#print axioms over_smul
#print axioms rest_sum
#print axioms on_dial
#print axioms difference
#print axioms over_course
end Seconddial
