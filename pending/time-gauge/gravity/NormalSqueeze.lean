import NormalAct
import Mathlib.Tactic.Linarith

/-! # What a second-order squeeze forces on every state of an invariant domain -/
noncomputable section
namespace ADM.Quantum.NormalField
open Filter
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 180000

variable {D E : Type*} [AddCommGroup D] [Module ℂ D]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable {J : D →ₗ[ℂ] E} {B Q P : Op D}

theorem symmetric_expectation (b : Sym J B) (x : D) :
    (⟪J (B x), J x⟫_ℂ).im = 0 := by
  have e := inner_conj_symm (𝕜:=ℂ) (J x) (J (B x))
  have e' := b x x
  have h := congrArg Complex.im e
  simp only [Complex.conj_im] at h
  rw [← e'] at h
  linarith

/-- A single commutator on the common domain already controls the field
on one state by the same field on its image under the generator. -/
theorem squeeze_estimate (b : Sym J B) {a : ℝ}
    (heat : move B Q = (a:ℂ) • Q) (x : D) :
    a * ‖J (Q x)‖ ≤ ‖J (Q (B x))‖ := by
  have h := symmetric_expectation b (Q x)
  have e : B (Q x) = Q (B x) - Complex.I • ((a:ℂ) • Q x) :=
    recover (show move B Q x = _ by rw [heat]; rfl)
  rw [e,map_sub,map_smul,map_smul,inner_sub_left,inner_smul_left,inner_smul_left,
    Complex.conj_I,Complex.conj_ofReal,inner_self_eq_norm_sq_to_K] at h
  have h' : a * ‖J (Q x)‖^2 = -(⟪J (Q (B x)),J (Q x)⟫_ℂ).im := by
    simp only [Complex.sub_im,neg_mul,Complex.neg_im,Complex.I_mul_im,
      RCLike.ofReal_eq_complex_ofReal,← Complex.ofReal_pow,← Complex.ofReal_mul,Complex.ofReal_re] at h
    linarith
  by_cases hn : ‖J (Q x)‖ = 0
  · rw [hn,mul_zero]
    exact norm_nonneg _
  apply le_of_mul_le_mul_right _ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hn))
  rw [mul_assoc,← sq,h']
  exact (neg_le_abs _).trans ((Complex.abs_im_le_norm _).trans (norm_inner_le_norm _ _))

theorem weak_ccr (p : Sym J P) (q : Sym J Q) {x : D} (hx : ‖J x‖ = 1)
    {a : ℝ} (he : move P Q = (a:ℂ) • (1 : Op D)) :
    |a| ≤ 2 * ‖J (P x)‖ * ‖J (Q x)‖ := by
  have h := congrArg (fun X : Op D => ⟪J x, J (X x)⟫_ℂ) he
  dsimp only at h
  rw [move_apply,map_smul,map_sub,inner_smul_right,inner_sub_right,← p x (Q x),← q x (P x),
    LinearMap.smul_apply,Module.End.one_apply,map_smul,inner_smul_right,
    inner_self_eq_norm_sq_to_K,hx] at h
  simp only [RCLike.ofReal_one,one_pow,mul_one] at h
  rw [← Real.norm_eq_abs,← Complex.norm_real,← h,norm_mul,Complex.norm_I,one_mul]
  exact (norm_sub_le _ _).trans ((add_le_add (norm_inner_le_norm _ _)
    (norm_inner_le_norm _ _)).trans (le_of_eq (by ring)))

/-- A single order works on the domain. Constants can depend arbitrarily on each vector. -/
def OrderBound (J : D →ₗ[ℂ] E) (A : ℕ → Op D) (s : ℕ) : Prop :=
  ∀ x, ∃ C : ℝ, ∀ n : ℕ, 0 < n → ‖J (A n x)‖ ≤ C * (n:ℝ)^s

variable {A : ℕ → Op D} {s : ℕ}

theorem repeated (b : Sym J B)
    (heat : ∀ n : ℕ, move B (A n) = (((n:ℝ)^2:ℝ):ℂ) • A n)
    (ord : OrderBound J A s) (j : ℕ) (x : D) :
    ∃ C : ℝ, ∀ n : ℕ, 0 < n → (n:ℝ)^(2*j) * ‖J (A n x)‖ ≤ C * (n:ℝ)^s := by
  induction j generalizing x with
  | zero => simpa only [mul_zero,pow_zero,one_mul] using ord x
  | succ j ih =>
    obtain ⟨C,hC⟩ := ih (B x)
    refine ⟨C,fun n hn => ?_⟩
    rw [Nat.mul_succ,pow_add,mul_assoc]
    exact (mul_le_mul_of_nonneg_left (squeeze_estimate b (heat n) x)
      (by positivity)).trans (hC n hn)

#print axioms symmetric_expectation
#print axioms squeeze_estimate
#print axioms weak_ccr
#print axioms repeated
end ADM.Quantum.NormalField
