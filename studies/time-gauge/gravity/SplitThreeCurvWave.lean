import SplitThreeBase

/-! # The exact first Fourier mode of the centered derivative -/
noncomputable section
namespace ADM.Split.Three
open SplitLimit SplitWick TorusSpace Finset Filter SplitADM Repeat
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1050000
set_option maxRecDepth 3000


def c : R := cs 0

def lambda (n : ℕ) : ℝ := (Real.sin (mesh n) / mesh n)^2

theorem sin_ratio_pos (n : ℕ) (hn : 20 ≤ n) : 0 < Real.sin (mesh n) / mesh n := by
  refine div_pos (Real.sin_pos_of_pos_of_lt_pi (mesh_pos n) ?_) (mesh_pos n)
  rw [mesh,div_lt_iff₀ (by positivity : 0 < ((n+1:ℕ):ℝ))]
  have h : (2:ℝ) < ((n+1:ℕ):ℝ) := by exact_mod_cast (show 2 < n+1 by omega)
  rw [mul_comm 2]
  exact mul_lt_mul_of_pos_left h Real.pi_pos

theorem lambda_pos (n : ℕ) (hn : 20 ≤ n) : 0 < lambda n :=
  sq_pos_of_pos (sin_ratio_pos n hn)

theorem diff_c (n : ℕ) (i : I) :
    gridDiff n i r1 (sample n c) =
      if i = 0 then (-(Real.sin (mesh n) / mesh n)) • sample n (sn 0) else 0 := by
  rw [←sample_center,show r1.h n = mesh n by simp [r1,Radius.fixed,Radius.h]]
  funext x
  by_cases hi : i = 0
  · subst i
    simp only [if_true,sample,SplitLimit.center,map_smul,map_sub,eval_translate,
      c,cs_eval,sn_eval,Pi.add_apply,Pi.smul_apply,smul_eq_mul,axis,mul_one,
      Real.cos_add,Real.cos_neg,Real.sin_neg]
    ring
  · simp [hi,sample,SplitLimit.center,eval_translate,c,axis]

theorem diff_sin (n : ℕ) (i : I) :
    gridDiff n i r1 (sample n (sn 0)) =
      if i = 0 then (Real.sin (mesh n) / mesh n) • sample n c else 0 := by
  rw [←sample_center,show r1.h n = mesh n by simp [r1,Radius.fixed,Radius.h]]
  funext x
  by_cases hi : i = 0
  · subst i
    simp only [if_true,sample,SplitLimit.center,map_smul,map_sub,eval_translate,
      c,cs_eval,sn_eval,Pi.add_apply,Pi.smul_apply,smul_eq_mul,axis,mul_one,
      Real.sin_add,Real.cos_neg,Real.sin_neg]
    ring
  · simp [hi,sample,SplitLimit.center,eval_translate,axis]

theorem dd_c (n : ℕ) (i j : I) :
    gridDiff n j r1 (gridDiff n i r1 (sample n c)) =
      if i = 0 ∧ j = 0 then (-lambda n) • sample n c else 0 := by
  by_cases hi : i = 0
  · by_cases hj : j = 0
    · rw [diff_c,if_pos hi,map_smul,diff_sin,if_pos hj,if_pos ⟨hi,hj⟩,smul_smul,
        neg_mul,←sq,lambda]
    · simp [diff_c,diff_sin,hi,hj]
  · simp [diff_c,hi]

/-- Periodic summation by parts exchanges the squared cosine and sine norms. -/
theorem cosine_sq (n : ℕ) (hn : 20 ≤ n) :
    ∑ x : Cell n, (TorusSpace.eval (node n x) c)^2 = count n / 2 := by
  have h := mean_gridDiff n 0 r1 (sample n c) (sample n (sn 0))
  rw [diff_c,diff_sin,if_pos rfl,if_pos rfl,mul_smul_comm,smul_mul_assoc,
    map_smul,map_smul,smul_eq_mul,smul_eq_mul,neg_mul,neg_neg] at h
  have he := mul_left_cancel₀ (sin_ratio_pos n hn).ne' h
  rw [mean_eq,mean_eq] at he
  have hn' := mul_left_cancel₀ (inv_ne_zero (count_pos n).ne') he
  simp only [Pi.mul_apply,sample,←sq] at hn'
  have hs : (∑ x : Cell n, (TorusSpace.eval (node n x) (sn 0))^2) +
      (∑ x : Cell n, (TorusSpace.eval (node n x) c)^2) = count n := by
    rw [←sum_add_distrib]
    simp only [c,sn_eval,cs_eval,Real.sin_sq_add_cos_sq,Finset.sum_const,
      Finset.card_univ,nsmul_eq_mul,mul_one,card_site]
  linarith

#print axioms cosine_sq
#print axioms c
#print axioms lambda
#print axioms sin_ratio_pos
#print axioms lambda_pos
#print axioms diff_c
#print axioms diff_sin
#print axioms dd_c
end ADM.Split.Three
