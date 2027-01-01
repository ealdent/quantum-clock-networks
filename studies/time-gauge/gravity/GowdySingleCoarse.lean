import GowdySinglePOVM
import GowdySingleDisturbance

/-! # A coherent coarse readout of a finite instrument

The extra register stores only the residual after projection onto the
original input channel. Marginalizing it implements the requested
classical probabilities, while the error is the mean squared distance
between the real output amplitudes and their common target. -/

noncomputable section
namespace ADM.Gowdy.Single
open scoped InnerProductSpace
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 1600

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
attribute [local instance] InnerProductSpace.complexToReal
variable {A J : Type} [Fintype A] [Fintype J]
variable (B : Instrument A E) (f : A → Model J)

/-- Coherent amplitude for the empty residual register. -/
def weighted (j : J) : E →L[ℂ] E := ∑ i, (f i).amp j • B.effect i

private theorem weighted_inner (j : J) (x y : E) :
    ⟪weighted B f j x, y⟫_ℝ = ∑ i, (f i).amp j * ⟪B.branch i x, B.branch i y⟫_ℝ := by
  have h (i : A) : ⟪B.effect i x, y⟫_ℝ = ⟪B.branch i x, B.branch i y⟫_ℝ :=
    congrArg Complex.re (B.effect_inner i x y)
  simp only [weighted, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    sum_inner, real_inner_smul_left, h]

private def channel (r : J × Option A) : E →L[ℂ] E :=
  r.2.elim (weighted B f r.1)
    (fun i => (f i).amp r.1 • B.branch i - B.branch i * weighted B f r.1)

private theorem channel_born (x : E) (j : J) :
    ∑ i : Option A, ‖channel B f (j,i) x‖^2 =
      ∑ i, (f i).chance j * B.born x i := by
  have h := weighted_inner B f j x (weighted B f j x)
  rw [real_inner_self_eq_norm_sq] at h
  rw [Fintype.sum_option]
  simp only [channel, Option.elim_none, Option.elim_some, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.mul_apply, norm_sub_sq_real,
    real_inner_smul_left, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum, B.unit, ← h, Model.chance, Instrument.born]
  ring

/-- The coarse output and the residual register form a normalized instrument. -/
def coarse : Instrument (J × Option A) E where
  branch := channel B f
  unit x := by
    rw [Fintype.sum_prod_type]
    simp only [channel_born]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, Model.sum_chance, one_mul, Instrument.born, B.unit]

theorem coarse_none (j : J) :
    (coarse B f).branch (j,none) = weighted B f j := rfl

theorem coarse_some (j : J) (i : A) :
    (coarse B f).branch (j,some i) = (f i).amp j • B.branch i - B.branch i * weighted B f j :=
  rfl

theorem coarse_born (x : E) (j : J) :
    ∑ i, (coarse B f).born x (j,i) = ∑ i, (f i).chance j * B.born x i :=
  channel_born B f x j

/-- Ideal responses leave the residual register empty. -/
def ideal (A : Type) [Fintype A] (p : Model J) : Model (J × Option A) where
  amp r := r.2.elim (p.amp r.1) (fun _ => 0)
  unit := by
    simp [Fintype.sum_prod_type, Fintype.sum_option, p.unit]

private theorem coarse_inner (p : Model J) (x y : E) :
    ⟪overlap (coarse B f) (ideal A p) x, y⟫_ℝ =
      ∑ i, (∑ j, p.amp j * (f i).amp j) * ⟪B.branch i x, B.branch i y⟫_ℝ := by
  rw [overlap_apply, Fintype.sum_prod_type]
  simp only [Fintype.sum_option, ideal, Option.elim_none, Option.elim_some,
    coarse_none, zero_smul, Finset.sum_const_zero, add_zero, sum_inner,
    real_inner_smul_left, weighted_inner, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

private theorem amplitude_dist (q p : Model J) :
    (∑ j, (q.amp j - p.amp j)^2) = 2 * (1 - ∑ j, p.amp j * q.amp j) := by
  simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, q.unit, p.unit]
  have h : (∑ j, 2 * q.amp j * p.amp j) = 2 * ∑ j, p.amp j * q.amp j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h]
  ring

theorem coarse_err (p : Model J) (x : E) :
    err (coarse B f) (ideal A p) x =
      ∑ i, (∑ j, ((f i).amp j - p.amp j)^2) * B.born x i := by
  rw [err_eq, coarse_inner]
  simp only [amplitude_dist, Instrument.born, real_inner_self_eq_norm_sq, mul_assoc,
    sub_mul, one_mul, ← Finset.mul_sum, Finset.sum_sub_distrib, B.unit]

private theorem coarse_symm (p : Model J) (x y : E) :
    ⟪overlap (coarse B f) (ideal A p) x, y⟫_ℝ =
      ⟪x, overlap (coarse B f) (ideal A p) y⟫_ℝ := by
  rw [real_inner_comm _ x, coarse_inner, coarse_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_comm (B.branch i x)]

theorem coarse_shots (p : Model J) (x : E) (n : ℕ) :
    err (shots (coarse B f) n) (iid (ideal A p) n) x ≤
      n * err (coarse B f) (ideal A p) x := by
  rw [err_eq, err_eq, overlap_power]
  linarith only [linear_power _ (coarse_symm B f p)
    (overlap_contraction (coarse B f) (ideal A p)) x n]

#print axioms weighted
#print axioms coarse
#print axioms coarse_none
#print axioms coarse_some
#print axioms coarse_born
#print axioms ideal
#print axioms coarse_err
#print axioms coarse_shots

end ADM.Gowdy.Single
