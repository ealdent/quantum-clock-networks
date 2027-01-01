import GravInsertionDifference

/-! # Every nontrivial dilation requires increasing degree in every smooth direction -/
noncomputable section
namespace ADM.Quantum.GravJoint.Local
open MeasureTheory Filter Polynomial GravStationary GravStationary.Local
open HalfFock.Dilation (Weighted μ WJ WJ_ae WJ_inj WJ_dense law_pos)
open scoped Topology InnerProductSpace ComplexConjugate
open Stationary (Critical)
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 2480
open HalfFock (d B)
open HalfFock.Variance (poly)
open HalfFock.Moments (probeAt poly_probe pairings pairings_ne)
open HalfFock.Insertion (jetRow jet_identity jet_zero)
open TorusSpace
open HalfFock.Dilation (factor)

def evolved (s : ℝ) (p : Bivariate) : Space := Rate.evolve s (J p)

theorem rows_evolved (s : ℝ) (k : ℕ) :
    ∀ᵐ t ∂μ, rows (evolved s) k t =
      (((Real.exp ((3/2)*s):ℂ) * (t:ℂ))^k) • evolved s 1 t := by
  let a := (3/2:ℝ)*s
  change ∀ᵐ t ∂μ, Rate.scale a (J (C (X^k))) t =
    ((Real.exp a:ℂ) * (t:ℂ))^k • Rate.scale a (J 1) t
  filter_upwards [Rate.scale_ae a (J (C (X^k))),Rate.scale_ae a (J 1),
      Rate.scaled_ae a (J_eval (C (X^k))),Rate.scaled_ae a (J_eval 1)] with t e h c d'
  have b : J (C (X^k)) (Real.exp a * t) =
      ((Real.exp a:ℂ) * (t:ℂ))^k • J 1 (Real.exp a * t) := by
    apply Lp.ext
    filter_upwards [c,d',Lp.coeFn_smul (((Real.exp a:ℂ) * (t:ℂ))^k)
        (J 1 (Real.exp a * t))] with w x y z
    rw [x,z,Pi.smul_apply,y,eval_C,eval_pow,eval_X,eval_one,eval_one,
      smul_eq_mul,mul_one,Complex.ofReal_mul]
  rw [e,h,b,smul_comm]

/-- The exact finite-difference signal in the corrected dilation. -/
theorem masked_evolved (s : ℝ) (n k : ℕ) :
    ∀ᵐ t ∂μ, masked n (rows (evolved s)) k t =
      ((weight X t * ((Real.exp ((3/2)*s):ℂ)-1) * (t:ℂ))^n *
        ((Real.exp ((3/2)*s):ℂ) * (t:ℂ))^k) • evolved s 1 t := by
  induction n generalizing k with
  | zero =>
    simp only [masked,pow_zero,one_mul]
    exact rows_evolved s k
  | succ n ih =>
    filter_upwards [masked_ae n (rows (evolved s)) k,ih (k+1),ih k] with t e a b
    rw [e,a,b,smul_smul,← sub_smul,smul_smul,pow_succ,pow_succ]
    congr 1
    ring

theorem rate_ne_one {s : ℝ} (hs : s ≠ 0) : (Real.exp ((3/2)*s):ℂ) - 1 ≠ 0 := by
  rw [sub_ne_zero,Ne,Complex.ofReal_eq_one,Real.exp_eq_one_iff]
  exact mul_ne_zero (by norm_num) hs

theorem masked_ne {s : ℝ} (hs : s ≠ 0) (n : ℕ) :
    masked n (rows (evolved s)) 0 ≠ 0 := by
  intro h
  have e : evolved s 1 = 0 := by
    apply Lp.ext
    filter_upwards [law_pos,masked_evolved s n 0,Lp.coeFn_zero Weighted 2 μ] with t ht b z
    rw [h,z,Pi.zero_apply,pow_zero,mul_one] at b
    rw [z,Pi.zero_apply]
    exact (smul_eq_zero.mp b.symm).resolve_left (pow_ne_zero _
      (mul_ne_zero (mul_ne_zero (weight_ne _ _) (rate_ne_one hs))
        (Complex.ofReal_ne_zero.mpr ht.ne')))
  have a := congrArg norm e
  rw [evolved,LinearIsometryEquiv.norm_map,J_unit,norm_zero] at a
  exact one_ne_zero a

/-- No fixed finite directional degree bound can occur frequently.
This applies to weak nets on all representatives and every smooth unit direction. -/
theorem Incoming.dilation_degree {ι : Type*} {l : Filter ι}
    {u : Interaction} {r : Critical u} {c : ι → Test u} {s : ℝ}
    (h : Incoming u r l c (fun p => Rate.evolve s (J p))) (hs : s ≠ 0)
    {f : R} (hf : B f f = 1) (n : ℕ) :
    ∀ᶠ i in l, ¬ Stops u r f n (c i) := by
  by_contra e
  have a : ∃ᶠ i in l, Stops u r f n (c i) := e
  exact masked_ne hs n (h.stopped hf a n 0 (by omega))

#print axioms masked_evolved
#print axioms Incoming.dilation_degree
end ADM.Quantum.GravJoint.Local
