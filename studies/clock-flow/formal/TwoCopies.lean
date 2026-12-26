import ClockFlow.Defect

/-! An explicit reversible realization on two copies of a real
Hilbert space. The mirror reverses the rotation. -/
noncomputable section
namespace ClockFlow.Rotation
open Module
variable {Y : Type*} [NormedAddCommGroup Y]

abbrev Double (Y : Type*) [NormedAddCommGroup Y] := PiLp 2 (fun _ : Fin 2 => Y)

def pair (x y : Y) : Double Y := WithLp.toLp 2 ![x,y]
@[simp] theorem fst (x y : Y) : pair x y 0 = x := rfl
@[simp] theorem snd (x y : Y) : pair x y 1 = y := rfl

theorem parts {x y : Double Y} (h : x 0 = y 0) (g : x 1 = y 1) : x = y :=
  PiLp.ext (Fin.forall_fin_two.mpr ⟨h,g⟩)

variable [InnerProductSpace ℝ Y] {S : Y →L[ℝ] Y}

theorem dot (x y : Double Y) :
    inner ℝ x y = inner ℝ (x 0) (y 0)+inner ℝ (x 1) (y 1) := by
  rw [PiLp.inner_apply,Fin.sum_univ_two]

theorem square (x : Double Y) : ‖x‖^2 = ‖x 0‖^2+‖x 1‖^2 := by
  simp only [← real_inner_self_eq_norm_sq,dot]

theorem first_le (x : Double Y) : ‖x 0‖ ≤ ‖x‖ := by
  nlinarith [square x,sq_nonneg ‖x 1‖,norm_nonneg x]

theorem pair_norm (x : Y) : ‖pair x 0‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp [square]

def flip : Double Y →ₗᵢ[ℝ] Double Y where
  toFun x := pair (x 0) (-x 1)
  map_add' x y := by apply parts <;> simp [PiLp.add_apply,add_comm]
  map_smul' r x := by apply parts <;> simp [PiLp.smul_apply]
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp [square]

theorem flip_twice (x : Double Y) : flip (flip x) = x := by
  change pair (x 0) (- -x 1) = _
  rw [neg_neg]
  exact parts rfl rfl

namespace Partner
variable (P : Partner S)

def forward : End ℝ (Double Y) where
  toFun x := pair (S (x 0)-P.R (x 1)) (P.R (x 0)+S (x 1))
  map_add' x y := by apply parts <;> simp [PiLp.add_apply] <;> abel
  map_smul' r x := by apply parts <;> simp [PiLp.smul_apply,smul_add,smul_sub]

@[simp] theorem first (x : Double Y) :
    P.forward x 0 = S (x 0)-P.R (x 1) := rfl
@[simp] theorem second (x : Double Y) :
    P.forward x 1 = P.R (x 0)+S (x 1) := rfl

theorem cancel (x : Double Y) : P.forward (flip (P.forward x)) = flip x := by
  change P.forward (pair (P.forward x 0) (-P.forward x 1)) = pair (x 0) (-x 1)
  apply parts <;> simp only [first,second,fst,snd,map_sub,map_add,map_neg,P.comm]
  · convert P.sq (x 0) using 1
    abel
  · conv_rhs => rw [← P.sq (x 1)]
    abel

theorem dual (h : S.toLinearMap.IsSymmetric) (x y : Double Y) :
    inner ℝ (P.forward x) y = inner ℝ x (flip (P.forward (flip y))) := by
  have e (a b : Y) : inner ℝ (S a) b = inner ℝ a (S b) := h a b
  change _ = inner ℝ x (pair (P.forward (pair (y 0) (-y 1)) 0)
    (-P.forward (pair (y 0) (-y 1)) 1))
  simp only [dot,first,second,fst,snd,map_neg,inner_add_left,inner_sub_left,inner_neg_right,
    inner_add_right,inner_sub_right,e,P.sym]
  ring

def rotate (h : S.toLinearMap.IsSymmetric) : Double Y ≃ₗᵢ[ℝ] Double Y where
  toFun := P.forward
  invFun x := flip (P.forward (flip x))
  map_add' := map_add _
  map_smul' := map_smul _
  left_inv x := by dsimp only; rw [P.cancel,flip_twice]
  right_inv x := by rw [P.cancel,flip_twice]
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖P.forward x‖^2 = _
    rw [← real_inner_self_eq_norm_sq,P.dual h,P.cancel,flip_twice,real_inner_self_eq_norm_sq]

end Partner
end ClockFlow.Rotation
