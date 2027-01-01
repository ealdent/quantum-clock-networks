import LieCompressHidden


/-! # Fixing the low coordinates by a single Householder reflection -/
noncomputable section
namespace ADM.Quantum.LieCompress
open Matrix
open scoped BigOperators Matrix ComplexConjugate
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 2500

variable {E H I : Type} [Fintype E] [DecidableEq E] [Fintype H] [DecidableEq H]
  [Fintype I] [DecidableEq I] {c e : ℝ}

def reflection (Q : Matrix I E ℂ) (c : ℝ) : Mat I :=
  1 - (1-c)⁻¹ • (Q * Qᴴ)

omit [Fintype I] [DecidableEq E] in
theorem reflection_hermitian (Q : Matrix I E ℂ) (c : ℝ) : (reflection Q c).IsHermitian := by
  rw [IsHermitian,reflection,conjTranspose_sub,conjTranspose_one,conjTranspose_smul,
    star_trivial,conjTranspose_mul,conjTranspose_conjTranspose]

theorem reflect {U V : Matrix I E ℂ} (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1)
    (h : Uᴴ * V = c • (1 : Mat E)) (hc : c ≠ 1) :
    let S := reflection (U-V) c
    S * U = V ∧ S * S = 1 := by
  have hh : Vᴴ * U = c • (1 : Mat E) := by
    simpa only [conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_smul,
      star_trivial,conjTranspose_one] using congrArg Matrix.conjTranspose h
  let Q := U-V
  have he : 1-c ≠ 0 := sub_ne_zero.mpr hc.symm
  have h₁ : Qᴴ * U = (1-c) • (1 : Mat E) := by
    rw [sub_smul,one_smul]
    unfold Q
    rw [conjTranspose_sub,Matrix.sub_mul,hU,hh]
  have h₂ : Qᴴ * Q = (2*(1-c)) • (1 : Mat E) := by
    change Qᴴ * (U-V) = _
    rw [Matrix.mul_sub,h₁,MulAction.mul_smul,two_smul,sub_smul,one_smul]
    have h₃ : Qᴴ * V = c • (1 : Mat E) - 1 := by
      unfold Q
      rw [conjTranspose_sub,Matrix.sub_mul,h,hV]
    rw [h₃]
    abel
  have h₄ : (Q * Qᴴ) * (Q * Qᴴ) = (2*(1-c)) • (Q * Qᴴ) := by
    rw [← Matrix.mul_assoc,Matrix.mul_assoc Q Qᴴ Q,h₂,Matrix.mul_smul,
      Matrix.mul_one,Matrix.smul_mul]
  change reflection Q c * U = V ∧ reflection Q c * reflection Q c = 1
  constructor
  · rw [reflection,Matrix.sub_mul,Matrix.one_mul,Matrix.smul_mul,Matrix.mul_assoc,h₁,
      Matrix.mul_smul,Matrix.mul_one,smul_smul,inv_mul_cancel₀ he,one_smul]
    exact sub_sub_cancel U V
  rw [reflection,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,
    Matrix.smul_mul,Matrix.mul_smul,h₄,smul_smul,smul_smul]
  have hs : (1-c)⁻¹ * (1-c)⁻¹ * (2*(1-c)) = 2*(1-c)⁻¹ := by field_simp
  rw [hs,MulAction.mul_smul,two_smul]
  abel


/-- Vertical concatenation with disjoint row labels. -/
def stack (X : Matrix I E ℂ) (Y : Matrix H E ℂ) : Matrix (I ⊕ H) E ℂ :=
  Matrix.of fun i j => Sum.elim (fun u => X u j) (fun v => Y v j) i

omit [DecidableEq I] [DecidableEq H] [Fintype E] [DecidableEq E] in
theorem stack_gram (X X' : Matrix I E ℂ) (Y Y' : Matrix H E ℂ) :
    (stack X Y)ᴴ * stack X' Y' = Xᴴ * X' + Yᴴ * Y' := by
  ext i j
  simp only [Matrix.mul_apply,Fintype.sum_sum_type,conjTranspose_apply,stack,of_apply,
    Sum.elim_inl,Sum.elim_inr,add_apply]

omit [DecidableEq I] [DecidableEq H] [Fintype E] [DecidableEq E] in
theorem block_stack (A : Mat I) (B : Mat H) (X : Matrix I E ℂ) (Y : Matrix H E ℂ) :
    fromBlocks A 0 0 B * stack X Y = stack (A*X) (B*Y) := by
  ext (i|i) j <;> simp [Matrix.mul_apply,Fintype.sum_sum_type,stack]

omit [DecidableEq I] [DecidableEq H] [Fintype I] [Fintype H] [DecidableEq E] in
theorem stack_mul (X : Matrix I E ℂ) (Y : Matrix H E ℂ) (A : Mat E) :
    stack X Y * A = stack (X*A) (Y*A) := by
  ext (i|i) j <;> rfl

def low (E H : Type) [DecidableEq E] : Matrix (E ⊕ H) E ℂ := stack 1 0

def mix (V : Matrix H E ℂ) (c e : ℝ) : Matrix (E ⊕ H) E ℂ :=
  stack (c • (1 : Mat E)) (e • V)

omit [DecidableEq H] in
theorem low_isometry (E H : Type) [Fintype E] [DecidableEq E] [Fintype H] :
    (low E H)ᴴ * low E H = 1 := by
  rw [low,stack_gram,
    conjTranspose_one,Matrix.one_mul,Matrix.mul_zero,add_zero]

omit [DecidableEq H] in
theorem mix_isometry {V : Matrix H E ℂ} (hV : Vᴴ * V = 1)
    (hc : c^2 + e^2 = 1) :
    (mix V c e)ᴴ * mix V c e = 1 := by
  rw [mix,stack_gram,
    conjTranspose_smul,star_trivial,conjTranspose_smul,star_trivial,conjTranspose_one,
    Matrix.smul_mul,Matrix.one_mul,Matrix.smul_mul,Matrix.mul_smul,hV,
    smul_smul,smul_smul,← add_smul,← sq,← sq,hc,one_smul]

theorem swap_low {V : Matrix H E ℂ} (hV : Vᴴ * V = 1)
    (hc : c^2 + e^2 = 1) (h₁ : c ≠ 1) :
    ∃ S : Mat (E ⊕ H), S.IsHermitian ∧ S*S = 1 ∧ S * low E H = mix V c e := by
  have h : (low E H)ᴴ * mix V c e = c • (1 : Mat E) := by
    rw [low,mix,stack_gram,
      conjTranspose_one,Matrix.one_mul,conjTranspose_zero,Matrix.zero_mul,add_zero]
  obtain ⟨hs,hh⟩ := reflect (low_isometry E H) (mix_isometry hV hc) h h₁
  exact ⟨_,reflection_hermitian _ _,hh,hs⟩

#print axioms reflection
#print axioms reflection_hermitian
#print axioms reflect
#print axioms stack
#print axioms stack_gram
#print axioms block_stack
#print axioms stack_mul
#print axioms low
#print axioms mix
#print axioms low_isometry
#print axioms mix_isometry
#print axioms swap_low
end ADM.Quantum.LieCompress
