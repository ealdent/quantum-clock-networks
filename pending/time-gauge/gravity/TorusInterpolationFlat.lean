import TorusInterpolationFlatSeries

/-! # Coercivity in the flat metric gauge and control of projected residuals -/
noncomputable section
namespace ADM.Quantum.TorusInterpolation
open TorusSpace TorusSpace.KernelTrace

variable {ι : Type}

open TorusAtlas.Complementary
open TorusAtlas.Project (readout readout_rapid expansion_pair total_expansion)
open TensorForm (Index K K_pos K_ge_one)
open LatticeGauge (parts)
open TorusLapse (flatGauge JX)
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2800
set_option maxHeartbeats 820000

theorem poincare {f : R} (hm : avg f = 0) :
    avg (f*f) ≤ -avg (f * lap f) := by
  simpa only [hm, zero_pow (by decide : 2 ≠ 0), sub_zero] using poincare_centered f

theorem gradient_energy (X : Vec R) :
    avg (pair (JX X) (JX X)) = ∑ j, -avg (X j * lap (X j)) := by
  simp only [pair,JX,jac,map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [lap_apply,Finset.mul_sum,map_sum,parts,← Finset.sum_neg_distrib,neg_neg]

theorem vector_poincare (X : Vec R) (hm : ∀ j, avg (X j) = 0) :
    avg (dot X X) ≤ avg (pair (JX X) (JX X)) := by
  rw [gradient_energy,dot,map_sum]
  exact Finset.sum_le_sum fun j _ => poincare (hm j)

theorem flat_exact (f : R) (X : Vec R) :
    avg (pair (flatGauge f X) (flatGauge f X)) =
      avg (f*f) + 2 * avg ((-f - chart.div X)^2) + 2 * avg (pair (JX X) (JX X)) := by
  have h := LatticeGauge.complete X (-f)
  have he : (-f) • (delta : Tensor R) - LatticeGauge.strain X =
      (-1:ℝ) • flatGauge f X := by
    funext i j
    apply eval_ext
    intro x
    simp only [flatGauge,Pi.smul_apply,Pi.sub_apply,Pi.add_apply,smul_eq_mul,map_neg,
      map_smul,map_add,map_sub,map_mul]
    ring
  rw [he,LatticeLift.rate_pair,LatticeLift.pair_rate,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
    neg_one_mul,neg_one_mul,neg_neg,show (-f)^2 = f*f by ring] at h
  exact h

/-- The gradient term is retained at unit cost. -/
theorem flat_strong (f : R) (X : Vec R) (hm : ∀ j, avg (X j) = 0) :
    avg (f*f) + avg (dot X X) + avg (pair (JX X) (JX X)) ≤
      avg (pair (flatGauge f X) (flatGauge f X)) := by
  rw [flat_exact]
  linarith only [vector_poincare X hm, LatticeGauge.square (-f - chart.div X)]

theorem flat_bound : ∃ C > (0:ℝ), ∀ (f : R) (X : Vec R), (∀ j, avg (X j) = 0) →
    avg (f*f) + avg (dot X X) ≤ C * avg (pair (flatGauge f X) (flatGauge f X)) := by
  refine ⟨1,one_pos,fun f X hm => ?_⟩
  rw [one_mul]
  exact (le_add_of_nonneg_right (LatticeGauge.normSq (JX X))).trans (flat_strong f X hm)

/-- No centering condition on the source V. The constant part contributes zero. -/
theorem poisson_bound (V : R) : -avg (poisson V * lap (poisson V)) ≤ avg (V*V) := by
  have h := poincare (poisson_mean V)
  have e : avg (poisson V * lap (poisson V)) = avg (poisson V * V) := by
    rw [lap_poisson,mul_sub,mul_smul_comm,mul_one,map_sub,map_smul,poisson_mean,smul_zero,sub_zero]
  rw [e] at h ⊢
  have he := LatticeGauge.square (poisson V + V)
  rw [add_sq,pow_two,pow_two, mul_assoc, two_mul (poisson V * V),map_add,map_add,map_add] at he
  linarith only [he,h]

theorem potential_bound (V : Vec R) :
    avg (pair (JX (potential V)) (JX (potential V))) ≤ avg (dot V V) := by
  rw [gradient_energy,dot,map_sum]
  exact Finset.sum_le_sum fun j _ => poisson_bound (V j)

theorem residual_bound : ∃ C > (0:ℝ), ∀ (S : R) (V : Vec R),
    residualNormSq S V ≤ C * (avg (S*S) + avg (dot V V)) := by
  refine ⟨4,by norm_num,fun S V => ?_⟩
  rw [residualNormSq,← pow_two S]
  linarith only [potential_bound V,LatticeGauge.square S]

#print axioms flat_strong
#print axioms flat_bound
#print axioms residual_bound

end ADM.Quantum.TorusInterpolation
