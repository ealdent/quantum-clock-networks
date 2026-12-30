import ModularTime.Eigen

/-! Realize the three orthogonal vectors by two honest sign tests. -/
namespace ModularTime.Swap.Diagonal
open Real Finset
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def reflection (v : V) (a : ℝ) : V →ₗ[ℝ] V where
  toFun x := x - (a * inner ℝ v x) • v
  map_add' x y := by simp only [inner_add_right]; module
  map_smul' r x := by simp only [real_inner_smul_right,RingHom.id_apply]; module

theorem sharp (v : V) (a : ℝ) (h : a * ‖v‖^2 = 2) : Sign (reflection v a) := by
  constructor
  · intro x
    simp only [reflection,LinearMap.coe_mk,AddHom.coe_mk,inner_sub_right,
      real_inner_smul_right,real_inner_self_eq_norm_sq]
    rw [show a * inner ℝ v x * ‖v‖^2 = 2*inner ℝ v x by
      linarith only [congrArg (fun z => z * inner ℝ v x) h]]
    module
  · intro x y
    simp only [reflection,LinearMap.coe_mk,AddHom.coe_mk,inner_sub_left,
      inner_sub_right, real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq]
    rw [real_inner_comm v x]
    linarith only [congrArg (fun z => z * (a * inner ℝ v x * inner ℝ v y)) h]

theorem realize (c w x : V) (unit : ‖x‖ = 1) (p : 0 < ‖c‖^2)
    (b : ‖c‖^2 + ‖w‖^2 = 1) (orth : inner ℝ c w = 0)
    (i : inner ℝ c x = 0) (j : inner ℝ w x = 0) :
    ∃ A B : V →ₗ[ℝ] V, Sign A ∧ Sign B ∧ A x = x ∧
      minus A B x = c ∧ plus A B x = w := by
  let A := reflection c (2/‖c‖^2)
  let B := reflection (x-(c+w)) 1
  have pa : Sign A := sharp c _ (div_mul_cancel₀ _ p.ne')
  have pb : Sign B := by
    apply sharp
    rw [norm_sub_sq_real,unit,real_inner_comm (c+w) x,inner_add_left,i,j,norm_add_sq_real,
      orth]
    linarith
  have ax : A x = x := by simp [A,reflection,i]
  have ac : A c = -c := by
    simp only [A,reflection,LinearMap.coe_mk,AddHom.coe_mk,real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ p.ne']
    module
  have aw : A w = w := by simp [A,reflection,orth]
  have bx : B x = c+w := by
    simp [B,reflection,inner_sub_left,inner_add_left,real_inner_self_eq_norm_sq,unit,i,j]
  refine ⟨A,B,pa,pb,ax,?_,?_⟩ <;> simp only [minus,plus,ax,bx,map_add,ac,aw] <;> module

end
end ModularTime.Swap.Diagonal
