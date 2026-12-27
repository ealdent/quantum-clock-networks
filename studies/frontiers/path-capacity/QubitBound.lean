import Frontiers.path_capacity.extensions.QubitSpread

/-! Arbitrary finite qubit ensembles. A single mean fidelity suffices for
a sharp bound on Holevo information. No ordering of the labels is needed. -/
namespace PathQubit
open Real Matrix SignalInfo SignalRead Finset
open scoped MatrixOrder ComplexOrder
noncomputable section

variable {n : ℕ} (R : Ensemble n (Fin 2)) {p : Fin n → ℝ}
variable (hp : ∀ i, 0 < p i) (sp : ∑ i, p i = 1)
include hp sp

theorem mean_range : meanFidelity R p ∈ Set.Icc (1/2:ℝ) 1 := by
  have t := height_range (R.mix_pos hp) (trace_mix R sp)
  constructor
  · nlinarith [t.1,t.2,spread R hp sp,sq_nonneg (averageHeight R p)]
  have u := compare (g:=fun _ _ => 1) hp (fun i j =>
    pow_le_pow_left₀ (root_ge _ _) (root_le (R.ps i) (R.ps j) (R.tr i) (R.tr j)) 2 |>.trans
      (one_pow _).le)
  simpa only [pairs,mul_one,sp,meanFidelity] using u

theorem domain : 2 * (1 - meanFidelity R p) ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨a,b⟩ := mean_range R hp sp
  exact ⟨by linarith,by linarith⟩

theorem difference :
    R.chi hp ≤ ent (height (R.mix p)^2) - ent (averageHeight R p ^ 2) := by
  rw [Ensemble.chi,state_entropy (R.mix_pos hp) (trace_mix R sp)]
  apply sub_le_sub_left
  simp only [state_entropy (R.ps _) (R.tr _)]
  exact cost_of_mixing hp sp (fun i => height_range (R.ps i) (R.tr i))

theorem entropy_bound : R.chi hp ≤ ent (2 * (1 - meanFidelity R p)) := by
  obtain ⟨a,b⟩ := height_range (R.mix_pos hp) (trace_mix R sp)
  apply (difference R hp sp).trans
  exact sub_le_iff_le_add.mpr
    (subadd ⟨sq_nonneg _,by nlinarith⟩ (domain R hp sp).1 (sq_nonneg _) (spread R hp sp))

theorem strict (v : meanFidelity R p < 1) (u : 0 < averageHeight R p) :
    R.chi hp < ent (2 * (1 - meanFidelity R p)) := by
  obtain ⟨a,b⟩ := height_range (R.mix_pos hp) (trace_mix R sp)
  apply lt_of_le_of_lt (difference R hp sp)
  exact sub_lt_iff_lt_add.mpr
    (subadd_lt ⟨sq_nonneg _,by nlinarith⟩ (by linarith) (by positivity) (spread R hp sp))

theorem pure_equal (d : ∀ i, (R.state i).det = 0) :
    R.chi hp = ent (2 * (1 - meanFidelity R p)) := by
  have e (i : Fin n) : height (R.state i) = 0 := by simp [height,d]
  rw [Ensemble.chi,state_entropy (R.mix_pos hp) (trace_mix R sp),spread R hp sp]
  simp [averageHeight,e,state_entropy (R.ps _) (R.tr _),ent_zero]

theorem equality (v : meanFidelity R p < 1) :
    R.chi hp = ent (2 * (1 - meanFidelity R p)) ↔ ∀ i, (R.state i).det = 0 := by
  refine ⟨fun e i => ?_,pure_equal R hp sp⟩
  have w : averageHeight R p ≤ 0 := le_of_not_gt fun l => (strict R hp sp v l).ne e
  have g (j : Fin n) := (height_range (R.ps j) (R.tr j)).1
  have h := le_antisymm w (sum_nonneg fun j _ => mul_nonneg (hp j).le (g j))
  have k := (sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (hp j).le (g j))).mp
    h i (mem_univ i)
  have t := height_sq (R.ps i)
  rw [(mul_eq_zero.mp k).resolve_left (hp i).ne'] at t
  exact Complex.ext (by rw [Complex.zero_re];linarith)
    (Complex.nonneg_iff.mp (R.ps i).det_nonneg).2.symm

end
end PathQubit
