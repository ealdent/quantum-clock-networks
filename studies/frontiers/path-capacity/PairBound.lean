import Frontiers.path_capacity.extensions.Angles
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-! Any finite-output pair of mixed states and any positive priors.
Reduce to a real weighted Gram matrix using the finite noisy-signal
theorem. Its determinant controls the smaller eigenvalue. -/
namespace PathCode
open Real Matrix Finset SignalInfo SignalRead
noncomputable section

theorem smaller {a b c : ℝ} (t : a+b=1) (h : a*b ≤ (1-c^2)/4)
    (e : a ≤ b) (n : 0 ≤ c) : a ≤ (1-c)/2 := by
  by_contra! k
  have r : 0 ≤ b-a := sub_nonneg.mpr e
  have u := sq_lt_sq₀ r n |>.mpr (show b-a < c by linarith)
  nlinarith [congrArg (fun x : ℝ => x^2) t]

theorem two_weights {a b c : ℝ} (t : a+b=1) (h : a*b ≤ (1-c^2)/4)
    (n : 0 ≤ a) (m : 0 ≤ b) (l : 0 ≤ c) (r : c ≤ 1) :
    negMulLog a + negMulLog b ≤ binEntropy ((1-c)/2) := by
  have z : (1-c)/2 ∈ Set.Icc (0:ℝ) 2⁻¹ := by
    constructor <;> norm_num <;> linarith
  rcases le_total a b with e|e
  · have a0 : a ∈ Set.Icc (0:ℝ) 2⁻¹ := ⟨n,by norm_num;linarith⟩
    have u := binEntropy_strictMonoOn.monotoneOn a0 z (smaller t h e l)
    rwa [binEntropy_eq_negMulLog_add_negMulLog_one_sub,show 1-a=b by linarith] at u
  · rw [add_comm] at t ⊢
    rw [mul_comm] at h
    have b0 : b ∈ Set.Icc (0:ℝ) 2⁻¹ := ⟨m,by norm_num;linarith⟩
    have u := binEntropy_strictMonoOn.monotoneOn b0 z (smaller t h e l)
    rwa [binEntropy_eq_negMulLog_add_negMulLog_one_sub,show 1-b=a by linarith] at u

variable {p : Fin 2 → ℝ} {c : ℝ} {G : RMat (Fin 2)}

theorem pair_det (hp : ∀ i, 0 < p i) (sp : ∑ i, p i = 1)
    (l : 0 ≤ c) (r : c ≤ 1) (f : G ∈ Feasible p (fun _ _ => c)) :
    G.det ≤ (1-c^2)/4 := by
  have a := mul_pos (hp 0) (hp 1)
  have b := pow_le_pow_left₀ (mul_nonneg (sqrt_nonneg _) l) (f.2.2 0 1 (by decide)) 2
  rw [mul_pow,Real.sq_sqrt a.le] at b
  have u : p 0*p 1 ≤ 1/4 := by
    rw [Fin.sum_univ_two] at sp
    nlinarith [sq_nonneg (p 0-p 1),congrArg (fun x : ℝ => x^2) sp]
  have d : G 1 0 = G 0 1 := f.1.isHermitian.apply 0 1
  rw [det_fin_two,f.2.1,f.2.1,d]
  nlinarith [mul_le_mul_of_nonneg_right u (show 0 ≤ 1-c^2 by nlinarith)]

theorem pair_entropy (hp : ∀ i, 0 < p i) (sp : ∑ i, p i = 1)
    (l : 0 ≤ c) (r : c ≤ 1) (f : G ∈ Feasible p (fun _ _ => c)) :
    seriesEntropy G ≤ binEntropy ((1-c)/2) := by
  have tr : G.trace = 1 := by simp only [trace,diag_apply,f.2.1,sp]
  have t := f.1.isHermitian.trace_eq_sum_eigenvalues
  have u := pair_det hp sp l r f
  rw [tr,Fin.sum_univ_two] at t
  rw [f.1.isHermitian.det_eq_prod_eigenvalues,Fin.prod_univ_two] at u
  rw [by_eigen f.1 tr,Fin.sum_univ_two]
  exact two_weights t.symm u (f.1.eigenvalues_nonneg _) (f.1.eigenvalues_nonneg _) l r

theorem mixed_pair (hp : ∀ i, 0 < p i) (sp : ∑ i, p i = 1)
    {E : Type} [Fintype E] [DecidableEq E] [Nonempty E] (R : Ensemble 2 E)
    (l : 0 ≤ c) (r : c ≤ 1) (h : c ≤ root (R.state 0) (R.state 1)) :
    R.chi hp ≤ binEntropy ((1-c)/2) := by
  obtain ⟨G,f,_,_,v⟩ := closed_bound hp sp (c:=fun _ _ => c) (fun _ _ => rfl) (fun _ _ _ => r)
  apply le_trans _ (pair_entropy hp sp l r f)
  apply v E R
  intro i j ne
  fin_cases i <;> fin_cases j
  · exact (ne rfl).elim
  · exact h
  · rw [root_symm]; exact h
  · exact (ne rfl).elim

end
end PathCode
