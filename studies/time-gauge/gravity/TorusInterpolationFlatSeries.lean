import TorusComplementStability

/-! # Scalar Parseval identity from the tensor Poisson kernel on the torus

Trace over the nine matrix units. At each frequency the tensor
projector has rank two, accounting for the factor two below.
-/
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

theorem lap_pair (f g : R) : avg (lap f * g) = avg (f * lap g) := by
  simp only [lap_apply, Finset.sum_mul, Finset.mul_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [parts, parts, neg_neg]

theorem lap_read (f : R) (a b : I) (i : Index) :
    readout (source (lap f) a b) i = -(K i)^2 * readout (source f a b) i := by
  obtain ⟨p,l,t⟩ := i
  rw [source_read,source_read,lap_test,K,LatticeTT.freq_sq]
  ring

theorem pair_source (A : Tensor R) (f : R) (a b : I) :
    pair A (source f a b) = A a b * f := by
  simp only [pair,source,mul_ite,mul_zero]
  simp

theorem scalar_series (f g : R) (a b : I) :
    HasSum (fun i => readout (source f a b) i * readout (source g a b) i)
      (avg (lap (inverseTT (source f a b) a b) * g)) := by
  rw [lap_pair, ← pair_source]
  refine (expansion_pair (total_expansion (lower_rapid (readout_rapid (source f a b))))
    (source (lap g) a b)).congr_fun ?_
  intro i
  rw [lowerMode,lap_read]
  have h := (K_pos i).ne'
  field_simp

theorem parseval (f g : R) :
    2 * avg ((f - avg f • (1:R)) * g) =
      ∑ a, ∑ b, ∑' i, readout (source f a b) i * readout (source g a b) i := by
  simp_rw [(scalar_series f g _ _).tsum_eq]
  rw [← lap_poisson,poisson,map_sub,map_smul,lap_one,smul_zero,sub_zero,
    integralKernel,map_smul,smul_mul_assoc,map_smul,smul_eq_mul]
  simp only [map_sum,Finset.sum_mul]
  ring

/-- The nonconstant spectrum of minus the Laplacian starts at one. -/
theorem poincare_centered (f : R) :
    avg (f*f) - (avg f)^2 ≤ -avg (f * lap f) := by
  have hp := parseval f (f + lap f)
  have hn : 2 * avg ((f - avg f • (1:R)) * (f + lap f)) ≤ 0 := by
    rw [hp]
    refine Finset.sum_nonpos fun a _ => Finset.sum_nonpos fun b _ => tsum_nonpos fun i => ?_
    have hd : source (f + lap f) a b = source f a b + source (lap f) a b := by
      funext x y
      by_cases hx : x = a <;> by_cases hy : y = b <;> simp [source,hx,hy]
    have hr : readout (source (f + lap f) a b) i =
        (1-(K i)^2) * readout (source f a b) i := by
      rw [hd,show readout (source f a b + source (lap f) a b) i =
        readout (source f a b) i + readout (source (lap f) a b) i by
          simp only [readout,pair_add,map_add],lap_read]
      ring
    rw [hr,← mul_assoc,mul_comm (readout _ i) _,mul_assoc,← pow_two]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (one_le_pow₀ (K_ge_one i))) (sq_nonneg _)
  rw [sub_mul,smul_mul_assoc,one_mul,mul_add,map_sub,map_add,map_smul,map_add,
    lap_mean,add_zero,smul_eq_mul] at hn
  linarith only [hn]

#print axioms scalar_series
#print axioms parseval
#print axioms poincare_centered

end ADM.Quantum.TorusInterpolation
