import Frontiers.path_capacity.extensions.DampedSignal

/-! A nonnegative scalar multiple of the identity and a nonnegative rank-one term certify the failure effect. The partner alone is measured. -/
namespace MixedDate
open RemoteTime PathClock PathMoments Matrix Finset SignalInfo MeasureTheory Real
open scoped MatrixOrder ComplexOrder
noncomputable section
variable {C : Clock 2}

open SignalRead DateBit ChosenDate
open Filter Topology

variable {x a q : ℝ} (l : 0 ≤ a) (v : a ≤ 1)

theorem matrix (x q : ℝ) :
    ((2*q) • (signal x a l v).avg balanced)ᵀ =
      (q*(1-a)) • (1:CMat (Fin 2)) + (q*a) • frame (fast x) := by
  have t : phase balanced 0 = 1 := by simp [phase,wave]
  ext i j
  rw [transpose_apply,Matrix.smul_apply,Orbit.avg_cell]
  change (2*q) • ((signal x a l v).init j i * phase balanced _) = _
  simp only [signal,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,vecMulVec_apply,
    Pi.star_apply,star_one,mul_one,frame,Matrix.of_apply,Complex.real_smul,
    Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_one,
    Complex.ofReal_ofNat]
  by_cases e : i = j
  · subst j
    simp only [ite_true,sub_self,t]
    ring
  rw [if_neg e,if_neg (Ne.symm e)]
  ring

theorem admissible (h : 0 < x) (z : x ≤ π/2) (p : 0 < q)
    (w : q*(1+a*cos x) ≤ 1) :
    (1 - (2*q) • (signal x a l v).avg balanced).PosSemidef := by
  have u := decompose (fast x) (x:=x) (by simp [fast]) (q*a)
  let r := Axis.ket (-star (wave x))
  have k : (1 - (2*q) • (signal x a l v).avg balanced)ᵀ =
      (1 - q*(1+a*cos x)) • (1 : CMat (Fin 2)) +
      (q*a*cos x) • vecMulVec r (star r) := by
    rw [transpose_sub,transpose_one,matrix,add_comm ((q*(1-a)) • (1:CMat (Fin 2))),
      ← sub_sub,u]
    rw [add_sub_right_comm,← sub_smul]
    have e : 1-q*a*(1+cos x)-q*(1-a) = 1-q*(1+a*cos x) := by ring
    rw [e]
  have m : 0 ≤ q*a*cos x :=
    mul_nonneg (mul_nonneg p.le l) (cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos],z⟩)
  have b := ((PosSemidef.one (n:=Fin 2) (R:=ℂ)).smul (sub_nonneg.mpr w)).add
    ((posSemidef_vecMulVec_self_star r).smul m)
  rw [← k] at b
  simpa only [transpose_transpose] using b.transpose

theorem supplied (h : 0 < x) (z : x ≤ π/2) (p : 0 < q)
    (w : q*(1+a*cos x) ≤ 1) :
    delivers (signal x a l v) (mixture (Measure.dirac start) (Measure.dirac finish))
      q (marginalState (fast x)) := by
  rw [ChosenDate.ends,marginal h]
  exact from_bell _ _ _ p.le (admissible l v h z p w)

end
end MixedDate
