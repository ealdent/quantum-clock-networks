import Formal.RingPlay

/-!
Trace normalization on the complete padded input. The reference mass
is a bookkeeping probability, distinct from the probability of a
sensing input. A vanishing reference mass annihilates the branch.
-/
noncomputable section
namespace RingTrace
open RingObservation RingAffine RingGram RingPlay Matrix RingKraus
open scoped ComplexOrder MatrixOrder

variable {I E K J : Type} [Fintype I] [Fintype E] [DecidableEq E] [Fintype J]
    [Fintype K] [Nonempty K]
    {e : Basis E J K} {R : RingHaar.Ring E} {M : States E K}

def Positive (M : States E K) := ∀ j, (M j).PosSemidef
def tr (A : Mat K) := A.trace.re
def normal (M : States E K) : States E K := fun i => (tr (M i))⁻¹ • M i
def charge (M : States E K) := base E K * ∏ i, tr (M i)
def rest (M : States E K) (a : E) := base E K * ∏ i ∈ Finset.univ.erase a, tr (M i)

omit [Nonempty K] in
theorem trace_nonneg {A : Mat K} (h : A.PosSemidef) : 0 ≤ tr A :=
  (Complex.nonneg_iff.mp h.trace_nonneg).1

omit [Nonempty K] in
theorem trace_null {A : Mat K} (h : A.PosSemidef) (zero : tr A = 0) : A = 0 :=
  h.trace_eq_zero_iff.mp (Complex.ext zero (Complex.nonneg_iff.mp h.trace_nonneg).2.symm)

omit [Fintype E] [DecidableEq E] [Nonempty K] in
theorem block (h : Positive M) (i : E) : BlockOK (normal M i) := by
  have ps := h i
  refine ⟨ps.smul (inv_nonneg.mpr (trace_nonneg ps)),?_⟩
  rw [normal,trace_smul,Complex.smul_re,smul_eq_mul]
  by_cases d : tr (M i) = 0
  · simp [d]
  · exact (inv_mul_cancel₀ d).le

omit [DecidableEq E] in
theorem nonneg (h : Positive M) : 0 ≤ charge M :=
  mul_nonneg (base_ok E K).1.le (Finset.prod_nonneg fun i _ => trace_nonneg (h i))

omit [Nonempty K] in
theorem split_charge (M : States E K) (a : E) : charge M = rest M a * tr (M a) := by
  rw [charge,rest,mul_assoc,Finset.prod_erase_mul _ _ (Finset.mem_univ a)]

omit [Nonempty K] in
theorem live_trace (ok : Positive M) (live : 0 < charge M) (a : E) : 0 < tr (M a) := by
  refine (trace_nonneg (ok a)).lt_of_ne ?_
  intro z
  rw [split_charge M a,← z,mul_zero] at live
  exact lt_irrefl _ live

omit [Nonempty K] in
theorem weighted (h : Positive M) (a : E) :
    charge M • normal M a = rest M a • M a := by
  rw [normal,split_charge M a,smul_smul]
  by_cases z : tr (M a) = 0
  · rw [trace_null (h a) z,smul_zero,smul_zero]
  · rw [mul_inv_cancel_right₀ z]

omit [Nonempty K] in
theorem unchanged {N : States E K} {a : E} (h : Change a M N) : rest N a = rest M a := by
  unfold rest
  congr 1
  exact Finset.prod_congr rfl fun j hj => congrArg tr (h j (Finset.mem_erase.mp hj).1)

variable {N : I → States E K} {a : E}

omit [Nonempty K] in
theorem mass_sum (same : ∀ i, Change a M (N i)) (split : ∑ i, N i a = M a) :
    ∑ i, charge (N i) = charge M := by
  calc
    _ = ∑ i, rest M a * tr (N i a) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [split_charge _ a,unchanged (same i)]
    _ = _ := by
      rw [← Finset.mul_sum,split_charge M a]
      simp only [tr,← Complex.re_sum,← trace_sum,split]

omit [Nonempty K] in
theorem state_sum (ok : Positive M) (each : ∀ i, Positive (N i))
    (same : ∀ i, Change a M (N i)) (split : ∑ i, N i a = M a) (j : E) :
    ∑ i, charge (N i) • normal (N i) j = charge M • normal M j := by
  by_cases eq : j = a
  · subst j
    simp only [weighted ok,weighted (each _),unchanged (same _),← Finset.smul_sum,split]
  · have d (i : I) : normal (N i) j = normal M j := by simp only [normal,same i j eq]
    simp only [d,← Finset.sum_smul,mass_sum same split]

omit [Fintype E] [DecidableEq E] [Nonempty K] in
theorem pure_pos (v : Rows E K) : Positive (RingObservation.rank v) := by
  intro i
  rw [RingObservation.rank,pure_gram]
  exact posSemidef_conjTranspose_mul_self _

omit [DecidableEq E] in
theorem charge_identity [DecidableEq K] : charge (fun _ : E => (1 : Mat K)) = 1 := by
  have pos : (Fintype.card K : ℝ) ≠ 0 := by positivity
  simp only [charge,base,tr,Matrix.trace_one,Complex.natCast_re,Finset.prod_const,Finset.card_univ,
    ← mul_pow,one_div,inv_mul_cancel₀ pos,one_pow]

omit [Fintype E] [DecidableEq E] [Nonempty K] in
theorem normal_identity [DecidableEq K] :
    normal (fun _ : E => (1 : Mat K)) = reference E K := by
  funext i
  simp only [normal,tr,Matrix.trace_one,Complex.natCast_re,reference,one_div]

/-- The score is still unnormalized. Only live branches need a plan. -/
structure Ready (e : Basis E J K) (R : RingHaar.Ring E) (M : States E K) (x : ℝ) : Prop where
  ok : Positive M
  zero : charge M = 0 → x = 0
  plan : 0 < charge M → Nonempty (Plan e R (normal M) (x / charge M))

end RingTrace
