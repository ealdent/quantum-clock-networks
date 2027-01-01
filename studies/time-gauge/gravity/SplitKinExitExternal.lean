import SplitKinExitResponse

/-! # Uniform external matrix elements of the centered probes -/
noncomputable section
namespace ADM.Split.FlatPair.Kin
open SplitLimit SplitWick TorusSpace Finset Filter SplitADM Repeat
open scoped ComplexConjugate
open scoped BigOperators Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 950000
set_option maxRecDepth 3000

variable {n : ℕ}


open SplitWick.Wave.Cube (frame)

private theorem qcov (x : Cell n) (i j : I) :
    (Fock n).C (x,(i,i),false) (x,(j,j),false) =
      if i = j then (count n : ℂ) / 2 else 0 := by
  have hr : ((frame (n+1)).t : ℂ)^2 = (count n : ℂ) / 2 := by
    change (Wave.Cube.siteScale (n+1) : ℂ)^2 = _
    rw [← Complex.ofReal_pow, Wave.Cube.siteScale_sq, count]
    simp only [Complex.ofReal_div, Complex.ofReal_ofNat]
  rw [Fock, W.system, Wave.Frame.family_C]
  simp only [Grid.C, Prod.mk.injEq, and_self, hr, true_and]

private theorem cov_sum (x : Cell n) (a : Vec ℝ) :
    ∑ i, ∑ j, (a i : ℂ) * a j * (Fock n).C (x,(i,i),false) (x,(j,j),false) =
      (count n : ℂ) * pair a a / 2 := by
  simp only [qcov, mul_ite, mul_zero, sum_ite_eq, mem_univ, ↓reduceIte,
    pair, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum, Finset.sum_div]
  apply sum_congr rfl
  intro i _
  ring

theorem square_wick (x : Cell n) (a : Vec ℝ) :
    square x a = ∑ i, ∑ j, ((a i : ℂ) * a j) •
      (Fock n).W [(x,(i,i),false), (x,(j,j),false)] := by
  simp only [Family.W_two, smul_sub, smul_smul, Finset.sum_sub_distrib, ← Finset.sum_smul,
    cov_sum]
  rw [square, mode, Finset.sum_mul]
  simp only [Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_smul]
  congr 1
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [mul_comm (a j : ℂ)]

private theorem square_action (x : Cell n) (a : Vec ℝ) (v : Repeat.State) :
    Grid.gram (square x a 1) v = Grid.gram 1 (square x a v) := by
  simp only [square, Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    Module.End.one_apply, ← Finite.realizes.inner, map_sub, map_smul, inner_sub_left, inner_sub_right,
    inner_smul_left, inner_smul_right, map_div₀, map_mul, map_ofNat, Complex.conj_ofReal]
  simp only [Finite.realizes.inner, symmetric]

theorem square_external (a : Vec ℝ) (v : Repeat.State) :
    ∃ C : ℝ, 0 < C ∧ ∀ n, ∀ x : Cell n, ‖Grid.gram (square x a 1) v‖ ≤ C := by
  obtain ⟨c, hc, h⟩ := vacuum_word_bound v 2
  let B (i j : I) : ℝ := ‖(a i : ℂ) * a j‖ * c
  have hp : 0 ≤ ∑ i, ∑ j, B i j := sum_nonneg fun i _ => sum_nonneg fun j _ =>
    mul_nonneg (norm_nonneg _) hc.le
  refine ⟨(∑ i, ∑ j, B i j) + 1, by positivity, fun n x => ?_⟩
  apply le_trans _ (le_add_of_nonneg_right zero_le_one)
  rw [square_action, square_wick, ← Finite.realizes.inner]
  simp only [LinearMap.sum_apply, map_sum, inner_sum, LinearMap.smul_apply, Finite.realizes.inner,
    Grid.gram_smul_right]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (h n _ le_rfl) (norm_nonneg _)

theorem probe_external (v : Repeat.State) :
    ∃ C : ℝ, 0 < C ∧ ∀ n, ∀ x : Cell n, ‖Grid.gram (probe x) v‖ ≤ C := by
  obtain ⟨c, hc, h⟩ := square_external transA v
  obtain ⟨b, hb, k⟩ := square_external transB v
  refine ⟨‖(3 : ℂ)‖ * c + b, by positivity, fun n x => ?_⟩
  rw [probe_eq, Grid.gram_add_left, Grid.gram_smul_left, map_ofNat]
  refine (norm_add_le _ _).trans (add_le_add ?_ (k n x))
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (h n x) (norm_nonneg _)

#print axioms square_wick
#print axioms square_external
#print axioms probe_external

end ADM.Split.FlatPair.Kin
