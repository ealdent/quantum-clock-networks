import SplitDispersion
import SplitNyquistBase

/-! # Actual samples of integer axial waves on the finite torus -/
noncomputable section
namespace ADM.Split.Dispersion
open SplitLimit TorusSpace Finset SplitADM Repeat Real
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 900000
set_option maxRecDepth 3000
variable {n : ℕ} {k : ℤ}

/-- The nearest-neighbor second difference along axis zero. -/
def lap (u : Cell n → ℝ) (x : Cell n) : ℝ :=
  (u (x + rot n (arm 0 r1 n)) + u (x + rot n (-arm 0 r1 n)) - 2 * u x) / (mesh n)^2

/-- A frequency distinct from its negative modulo the side length. -/
def Nonalias (n : ℕ) (k : ℤ) : Prop := ¬ (((n+1 : ℕ) : ℤ) ∣ 2*k)

def cosProfile (k : ℤ) (δ : ℝ) : R :=
  ⟨fun x => cos ((k:ℝ) * x 0 + δ),
    ((contDiff_const.mul (contDiff_apply ℝ ℝ 0)).add contDiff_const).cos, by
      intro i x
      by_cases h : i = 0
      · simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,axis,h,↓reduceIte,mul_one]
        rw [mul_add,add_right_comm,cos_add_int_mul_two_pi]
      simp [axis,h]⟩

def cosMode (n : ℕ) (k : ℤ) (δ : ℝ) := sample n (cosProfile k δ)

def sinMode (n : ℕ) (k : ℤ) (δ : ℝ) := cosMode n k (δ - π/2)

theorem cosMode_apply (n : ℕ) (k : ℤ) (δ : ℝ) (x : Cell n) :
    cosMode n k δ x = cos ((k:ℝ) * node n x 0 + δ) := rfl

theorem sinMode_apply (n : ℕ) (k : ℤ) (δ : ℝ) (x : Cell n) :
    sinMode n k δ x = sin ((k:ℝ) * node n x 0 + δ) := by
  rw [sinMode,cosMode_apply,←add_sub_assoc,cos_sub_pi_div_two]

theorem cosMode_axial (n : ℕ) (k : ℤ) (δ : ℝ) : Axial (cosMode n k δ) := by
  intro x y he
  simp only [cosMode_apply,node,offset,lift,he]

theorem Axial.smul {u : Cell n → ℝ} (h : Axial u) (a : ℝ) : Axial (a • u) :=
  fun x y he => by rw [Pi.smul_apply,Pi.smul_apply,h x y he]

theorem cosMode_shift (n : ℕ) (k : ℤ) (δ : ℝ) (x : Cell n) (s : Offset) :
    cosMode n k δ (x + rot n s) =
      cosMode n k δ x * cos (k * offset n s 0) - sinMode n k δ x * sin (k * offset n s 0) := by
  rw [cosMode,←sample_translate,sample,eval_translate]
  change cos ((k:ℝ) * (node n x + offset n s) 0 + δ) = _
  rw [Pi.add_apply,mul_add,add_right_comm,cos_add,sinMode_apply]
  rfl

theorem sinMode_shift (n : ℕ) (k : ℤ) (δ : ℝ) (x : Cell n) (s : Offset) :
    sinMode n k δ (x + rot n s) =
      sinMode n k δ x * cos (k * offset n s 0) + cosMode n k δ x * sin (k * offset n s 0) := by
  rw [sinMode,cosMode_shift,cosMode_apply,sinMode_apply,←add_sub_assoc,cos_sub_pi_div_two,
    sin_sub_pi_div_two,cosMode_apply,neg_mul,sub_neg_eq_add]

#print axioms lap
#print axioms Nonalias
#print axioms cosProfile
#print axioms cosMode
#print axioms sinMode
#print axioms cosMode_apply
#print axioms sinMode_apply
#print axioms cosMode_axial
#print axioms Axial.smul
#print axioms cosMode_shift
#print axioms sinMode_shift
end ADM.Split.Dispersion
