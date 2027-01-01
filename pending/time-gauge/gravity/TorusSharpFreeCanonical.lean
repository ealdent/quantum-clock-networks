import TorusSharpFreeLadder

/-! # Five canonical pairs on a single invariant dense physical core -/
noncomputable section
namespace ADM.Quantum.Sharp.Free
open scoped Topology Real InnerProductSpace ComplexConjugate
open AntiWick (basis basis_left)
open AntiWick.Infinite (AllMode AllOcc neutral momentum ket ket_unit vacuum)
open NormalField (Op move)
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1100000

/-- Position normalized to vacuum rms 1/2. -/
def Q (i : Fin 5) : Op D := (1 / 2 : ℂ) • (lower i + raise i)

/-- Momentum normalized to vacuum rms |h|. -/
def P (h : ℝ) (i : Fin 5) : Op D := (-Complex.I * (h : ℂ)) • (lower i - raise i)

theorem Q_sym (i : Fin 5) : NormalField.Sym j (Q i) := by
  intro x y
  simp only [Q,LinearMap.smul_apply,LinearMap.add_apply,map_smul,map_add,inner_smul_left,
    inner_smul_right,inner_add_left,inner_add_right,(adjoint i) x y,(adjoint i).flip x y,
    map_div₀,map_one,map_ofNat]
  ring

theorem P_sym (h : ℝ) (i : Fin 5) : NormalField.Sym j (P h i) := by
  intro x y
  simp only [P,LinearMap.smul_apply,LinearMap.sub_apply,map_smul,map_sub,inner_smul_left,
    inner_smul_right,inner_sub_left,inner_sub_right,(adjoint i) x y,(adjoint i).flip x y,
    map_mul,map_neg,Complex.conj_I,Complex.conj_ofReal]
  ring

private theorem relations {R : Type} [Ring R] [Algebra ℂ R] (a b c d e : R)
    (hac : a*c = c*a) (hbd : b*d = d*b) (had : a*d = d*a+e) (hcb : c*b = b*c+e)
    (k : ℂ) :
    let q := fun u v : R => (1/2 : ℂ) • (u+v)
    let p := fun u v : R => k • (u-v)
    q a b * q c d = q c d * q a b ∧ p a b * p c d = p c d * p a b ∧
    p a b * q c d - q c d * p a b = k • e := by
  have plus : (a+b)*(c+d) = (c+d)*(a+b) := by
    simp only [add_mul,mul_add,hac,hbd,had,hcb]
    abel
  have minus : (a-b)*(c-d) = (c-d)*(a-b) := by
    simp only [sub_mul,mul_sub,hac,hbd,had,hcb]
    abel
  have mixed : (a-b)*(c+d) - (c+d)*(a-b) = (2 : ℂ) • e := by
    simp only [add_mul,mul_add,sub_mul,mul_sub,hac,hbd,had,hcb,two_smul]
    abel
  dsimp only
  refine ⟨?_,?_,?_⟩
  · simp only [smul_mul_assoc,mul_smul_comm,plus]
  · simp only [smul_mul_assoc,mul_smul_comm,minus]
  · rw [smul_mul_assoc,mul_smul_comm,mul_smul_comm,smul_mul_assoc,
      ← smul_sub,← smul_sub,mixed,smul_smul (1/2 : ℂ)]
    norm_num

private theorem all_relations (h : ℝ) (i k : Fin 5) :
    Q i * Q k = Q k * Q i ∧ P h i * P h k = P h k * P h i ∧
    P h i * Q k - Q k * P h i = (-Complex.I * (h : ℂ)) •
      (if i = k then (1 : Op D) else 0) := by
  refine relations (lower i) (raise i) (lower k) (raise k)
    (if i = k then (1 : Op D) else 0) (lower_comm _ _) (raise_comm _ _) ?_ ?_
    (-Complex.I * (h : ℂ))
  · split
    · subst k; exact lower_raise _
    · next hn => rw [lower_raise_ne hn,add_zero]
  · split
    · subst k; exact lower_raise _
    · next hn => rw [lower_raise_ne (Ne.symm hn),add_zero]

theorem Q_comm (i k : Fin 5) : Q i * Q k = Q k * Q i := (all_relations 0 i k).1

theorem P_comm (h : ℝ) (i k : Fin 5) : P h i * P h k = P h k * P h i :=
  (all_relations h i k).2.1

/-- The raw commutator has the sign [P,Q] = -ih on the same shear. -/
theorem commutator (h : ℝ) (i k : Fin 5) :
    P h i * Q k - Q k * P h i = (-Complex.I * (h : ℂ)) •
      (if i = k then (1 : Op D) else 0) := (all_relations h i k).2.2

theorem move_eq (h : ℝ) (i k : Fin 5) :
    move (P h i) (Q k) = (h : ℂ) • (if i = k then (1 : Op D) else 0) := by
  rw [move,commutator,smul_smul,← mul_assoc,mul_neg,Complex.I_mul_I,neg_neg,one_mul]

theorem canonical {h : ℝ} (hh : 0 < h) (i k : Fin 5) :
    ShearLift.actAt h (P h i) (Q k) = if i = k then 1 else 0 := by
  rw [ShearLift.actAt,move_eq,inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr hh.ne')]

#print axioms Q_sym
#print axioms P_sym
#print axioms Q_comm
#print axioms P_comm
#print axioms canonical

end ADM.Quantum.Sharp.Free
