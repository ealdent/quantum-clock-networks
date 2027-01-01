import JetWardBound

/-!
# Symmetric realizations on a narrow test span

Only matrix elements between the specified families appear. No value
of a physical realization on additional labels is required.
-/
noncomputable section
namespace ADM.Quantum.JetWard
open TorusSpace
open scoped InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 220000
set_option maxHeartbeats 1120000

variable {ι : Type} [DecidableEq ι] [Fintype ι]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

attribute [local instance] InnerProductSpace.complexToReal

def SkewC (w : ι → ℝ) (T : (ι → R) → E) :=
  ∀ h, Trig h → ∀ f g, ⟪response w h T f,T g⟫_ℂ + ⟪T f,response w h T g⟫_ℂ = 0

theorem real_of_complex {w : ι → ℝ} {T : (ι → R) → E} (he : SkewC w T) : Skew w T := by
  intro h hh f g
  exact congrArg Complex.re (he h hh f g)

theorem complex_vanish (o : ι) (w : ι → ℝ) (T : Family ι E) (hw : 1 < ∑ i, w i)
    {n : ℕ} (hk : Bound o n T) (he : SkewC w T) : T = 0 :=
  vanish o w T hw hk (real_of_complex he)

theorem complex_half (o : ι) (T : Family ι E) (hι : 3 ≤ Fintype.card ι)
    {n : ℕ} (hk : Bound o n T) (he : SkewC (fun _ => 1/2) T) : T = 0 :=
  half o T hι hk (real_of_complex he)

variable {W : Type*} [AddCommGroup W] [Module ℂ W] [Module ℝ W] [IsScalarTower ℝ ℂ W]

theorem of_symmetric (o : ι) (w : ι → ℝ) (T : Family ι W) (J : W →ₗ[ℂ] E)
    (hw : 1 < ∑ i, w i) {n : ℕ} (hk : Bound o n T)
    (hs : ∀ h, Trig h → ∀ f g, ⟪J (Complex.I • response w h T f),J (T g)⟫_ℂ =
      ⟪J (T f),J (Complex.I • response w h T g)⟫_ℂ) (f : ι → R) : J (T f) = 0 := by
  let U : Family ι E := (J.restrictScalars ℝ).compMultilinearMap T
  have hb : Bound o n U := hk.map (J.restrictScalars ℝ)
  have he : SkewC w U := by
    intro h hh a b
    have e := hs h hh a b
    rw [map_smul,map_smul,inner_smul_left,inner_smul_right,Complex.conj_I,neg_mul] at e
    have r (x : ι → R) : response w h U x = J (response w h T x) := by
      rw [response,response,map_sum]
      rfl
    rw [r,r]
    change ⟪J (response w h T a),J (T b)⟫_ℂ + ⟪J (T a),J (response w h T b)⟫_ℂ = 0
    apply mul_left_cancel₀ Complex.I_ne_zero
    rw [mul_zero,mul_add,← e,add_neg_cancel]
  exact MultilinearMap.congr_fun (complex_vanish o w U hw hb he) f

theorem half_symmetric (o : ι) (T : Family ι W) (J : W →ₗ[ℂ] E)
    (hι : 3 ≤ Fintype.card ι) {n : ℕ} (hk : Bound o n T)
    (hs : ∀ h, Trig h → ∀ f g,
      ⟪J (Complex.I • response (fun _ => 1/2) h T f),J (T g)⟫_ℂ =
      ⟪J (T f),J (Complex.I • response (fun _ => 1/2) h T g)⟫_ℂ) (f : ι → R) :
    J (T f) = 0 := by
  apply of_symmetric o (fun _ => 1/2) T J _ hk hs f
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have h : (3:ℝ) ≤ Fintype.card ι := by exact_mod_cast hι
  linarith

#print axioms complex_vanish
#print axioms of_symmetric
#print axioms half_symmetric
end ADM.Quantum.JetWard
