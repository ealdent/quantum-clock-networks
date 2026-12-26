import Formal.ClockInterveneEvidenceGram

/-! Normalize the weighted sector state on the original clock registers. Tensoring with any independent input preserves the comparison for all joint effects. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Decision
namespace Evidence
open scoped Classical
open Internal Filter
variable {A B L X : Type} {m n : ℕ}
def boost (c : ℝ) (S : Table A) : Table A := fun i j => (c:ℂ) * S i j

def covers (R S : Table A) (c : ℝ) := Positive (boost c S - R)

variable {R S : Table A} {c : ℝ}

theorem monotone (b : covers R S c) (s : Positive S) {d : ℝ} (h : c ≤ d) :
    covers R S d := by
  have g := plus_pos b (scale_pos s (sub_nonneg.mpr h))
  unfold covers
  convert g using 1
  funext i j
  simp [boost,sub_mul]

theorem independent (b : covers R S c) {τ : Table B} (s : Positive τ) :
    covers (tensor R τ) (tensor S τ) c := by
  have g := times_pos (lift_pos b (@Prod.fst A B)) (lift_pos s Prod.snd)
  unfold covers
  convert g using 1
  funext i j
  simp [tensor,withProgram,boost,sub_mul,mul_assoc]

variable [Fintype A]

theorem event (b : covers R S c) {E : Table A} (p : Positive E) :
    (weight R E).re ≤ c * (weight S E).re := by
  have g := unnormalized b p
  have e : weight (boost c S - R) E = (c:ℂ)*weight S E - weight R E := by
    simp only [weight,boost,Pi.sub_apply,sub_mul,mul_assoc,mul_sum,sum_sub_distrib]
  rw [e,sub_re,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero] at g
  exact sub_nonneg.mp g

theorem normalize (s : State R) {M : Table A} (g : Positive (M - R))
    {H : A → ℝ} (z : Invariant H M) :
    ∃ S, State S ∧ Invariant H S ∧ covers R S (total M).re := by
  have a : Positive M := by simpa only [sub_add_cancel] using plus_pos g (show Positive R from s.gram)
  have b : 0 ≤ (total (M-R)).re := by
    rw [total,re_sum]
    exact sum_nonneg fun _ _ => PairTest.diagonal _ g _
  have e : total (M-R) = total M - total R := by simp [total,sum_sub_distrib]
  rw [e,s.one,sub_re,one_re] at b
  have h : 0 < (total M).re := by linarith
  have p : ((total M).re:ℂ) ≠ 0 := ofReal_ne_zero.mpr h.ne'
  refine ⟨boost ((total M).re)⁻¹ M,⟨?_,scale_pos a (inv_nonneg.mpr h.le)⟩,?_,?_⟩
  · simp only [boost,total,← mul_sum,ofReal_inv]
    change ((total M).re:ℂ)⁻¹ * total M = 1
    conv_lhs => rhs; rw [← real_trace a]
    exact inv_mul_cancel₀ p
  · intro i j ne
    rw [boost,z i j ne,mul_zero]
  · have t : boost (total M).re (boost ((total M).re)⁻¹ M) = M := by
      funext i j
      rw [boost,boost,ofReal_inv,← mul_assoc,mul_inv_cancel₀ p,one_mul]
    rwa [covers,t]

theorem weighted [Fintype L] (s : State R) (a : A → L) {t : L → ℝ}
    (h : ∀ i, 0 < t i) (u : ∑ i, (t i)⁻¹ = 1)
    {H : A → ℝ} (g : ∀ i j, a i = a j → R i j ≠ 0 → H i = H j) :
    ∃ S, State S ∧ Invariant H S ∧ covers R S (∑ i, t (a i) * (R i i).re) := by
  rw [← factor]
  exact normalize s (more s.gram a h u) (still a H t R g)
end Evidence
end Decision

end ClockNetwork.Intervene.Visibility
