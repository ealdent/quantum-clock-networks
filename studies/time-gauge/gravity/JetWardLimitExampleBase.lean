import JetWardLimitExact
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# A two-moment counterexample on a common seven-dimensional space

The first coordinate is a spectator.  The other six are a real three-level
oscillator. Its central commutator on the first two levels suffices.
-/
noncomputable section
namespace ADM.Quantum.JetWard.Regulated.Example
open TorusSpace Filter
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1900000

abbrev V := EuclideanSpace ℝ (Fin 7)

def X : Module.End ℝ V where
  toFun v := !₂[0,v 3,v 4,v 1+v 5+v 6,v 2-v 5+v 6,v 3-v 4,v 3+v 4]
  map_add' x y := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [PiLp.add_apply] <;> ring
  map_smul' c x := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [PiLp.smul_apply] <;> ring

def Y : Module.End ℝ V where
  toFun v := !₂[0,v 4,-v 3,-v 2-v 5+v 6,v 1-v 5-v 6,-v 3-v 4,v 3-v 4]
  map_add' x y := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [PiLp.add_apply] <;> ring
  map_smul' c x := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [PiLp.smul_apply] <;> ring

theorem symm_X (v w : V) : ⟪X v,w⟫_ℝ = ⟪v,X w⟫_ℝ := by
  simp [PiLp.inner_apply,Fin.sum_univ_succ,X,RCLike.inner_apply]
  ring

theorem symm_Y (v w : V) : ⟪Y v,w⟫_ℝ = ⟪v,Y w⟫_ℝ := by
  simp [PiLp.inner_apply,Fin.sum_univ_succ,Y,RCLike.inner_apply]
  ring

@[local simp] private theorem vec2 (a b c d e f g : ℝ) :
    (![a,b,c,d,e,f,g] : Fin 7 → ℝ) 2 = c := rfl

@[local simp] private theorem vec3 (a b c d e f g : ℝ) :
    (![a,b,c,d,e,f,g] : Fin 7 → ℝ) 3 = d := rfl

@[local simp] private theorem vec4 (a b c d e f g : ℝ) :
    (![a,b,c,d,e,f,g] : Fin 7 → ℝ) 4 = e := rfl

@[local simp] private theorem vec5 (a b c d e f g : ℝ) :
    (![a,b,c,d,e,f,g] : Fin 7 → ℝ) 5 = f := rfl

@[local simp] private theorem vec6 (a b c d e f g : ℝ) :
    (![a,b,c,d,e,f,g] : Fin 7 → ℝ) 6 = g := rfl

def vac : V := !₂[1,0,0,0,0,0,0]
def low : V := !₂[0,1,0,0,0,0,0]
def J : Module.End ℝ V := X * Y - Y * X

theorem vac_X : X vac = 0 := by
  apply PiLp.ext
  intro i
  fin_cases i <;> norm_num [X,vac]

theorem vac_Y : Y vac = 0 := by
  apply PiLp.ext
  intro i
  fin_cases i <;> norm_num [Y,vac]

theorem J_low : J low = (2:ℝ) • (!₂[0,0,1,0,0,0,0] : V) := by
  apply PiLp.ext
  intro i
  fin_cases i <;> norm_num [J,X,Y,low,PiLp.sub_apply,PiLp.smul_apply]

theorem J_X : J (X low) = X (J low) := by
  rw [J_low]
  apply PiLp.ext
  intro i
  fin_cases i <;> norm_num [J,X,Y,low,PiLp.sub_apply,PiLp.smul_apply]

theorem J_Y : J (Y low) = Y (J low) := by
  rw [J_low]
  apply PiLp.ext
  intro i
  fin_cases i <;> norm_num [J,X,Y,low,PiLp.sub_apply,PiLp.smul_apply]

theorem J_X_sq : ‖J (X low)‖^2 = 4 := by
  rw [J_X,J_low,← real_inner_self_eq_norm_sq]
  norm_num [PiLp.inner_apply,Fin.sum_univ_succ,X,RCLike.inner_apply,PiLp.smul_apply]


theorem unit_vac : ⟪vac,vac⟫_ℝ = 1 := by
  norm_num [PiLp.inner_apply,Fin.sum_univ_succ,vac,RCLike.inner_apply]

theorem unit_low : ⟪low,low⟫_ℝ = 1 := by
  norm_num [PiLp.inner_apply,Fin.sum_univ_succ,low,RCLike.inner_apply]

theorem orthogonal : ⟪vac,low⟫_ℝ = 0 := by
  norm_num [PiLp.inner_apply,Fin.sum_univ_succ,vac,low,RCLike.inner_apply]

theorem X_low_sq : ⟪X low,X low⟫_ℝ = 1 := by
  norm_num [PiLp.inner_apply,Fin.sum_univ_succ,X,low,RCLike.inner_apply]

theorem X_low_perp : ⟪low,X low⟫_ℝ = 0 := by
  norm_num [PiLp.inner_apply,Fin.sum_univ_succ,X,low,RCLike.inner_apply]

theorem J_low_sq : ⟪J low,J low⟫_ℝ = 4 := by
  rw [J_low]
  norm_num [PiLp.inner_apply,Fin.sum_univ_succ,RCLike.inner_apply,PiLp.smul_apply]

theorem J_low_perp : ⟪J low,J (X low)⟫_ℝ = 0 := by
  rw [J_X,J_low]
  norm_num [PiLp.inner_apply,Fin.sum_univ_succ,X,RCLike.inner_apply,PiLp.smul_apply]

theorem J_XX_sq : ‖X (J (X low))‖^2 = 12 := by
  rw [J_X,J_low,← real_inner_self_eq_norm_sq]
  norm_num [PiLp.inner_apply,Fin.sum_univ_succ,X,RCLike.inner_apply,PiLp.smul_apply]

#print axioms J_XX_sq
#print axioms J_X
#print axioms J_Y
#print axioms J_X_sq
end ADM.Quantum.JetWard.Regulated.Example
