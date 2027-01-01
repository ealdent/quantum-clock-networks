import SlicePointerBase

/-! # One qubit, two controlled gates and two exhaustive output ports -/
noncomputable section
namespace ADM.Slice.Pointer
open Pair ContinuousLinearMap
open scoped Topology InnerProductSpace ComplexConjugate InnerProduct Real
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1400000


open Block (Full join join_sq)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Qubit and system, written as the two orthogonal ports of the qubit. -/
abbrev Ports (E : Type) := Full E E

def coin : ℂ := (Real.sqrt 2:ℂ) / 2

theorem coin_prod : coin * coin = 1/2 := by
  have h : (Real.sqrt 2:ℂ) * (Real.sqrt 2:ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)
  rw [coin,div_mul_div_comm,h]
  norm_num

theorem coin_norm : ‖coin‖^2 = 1/2 := by
  rw [coin,norm_div,Complex.norm_real,Real.norm_of_nonneg (by positivity),div_pow,
    Real.sq_sqrt (by norm_num)]
  norm_num

def split (v : Ports E) : Ports E :=
  join (coin • (v.ofLp.1+v.ofLp.2)) (coin • (v.ofLp.1-v.ofLp.2))

theorem split_join (x y : E) : split (join x y) =
    join (coin • (x+y)) (coin • (x-y)) := rfl

theorem split_twice (v : Ports E) : split (split v) = v := by
  conv_lhs => arg 1; unfold split
  rw [split_join,← smul_add,← smul_sub,smul_smul,smul_smul,coin_prod,
    show v.ofLp.1 + v.ofLp.2 + (v.ofLp.1 - v.ofLp.2) = (2:ℂ) • v.ofLp.1 by
      rw [two_smul]; abel,
    show v.ofLp.1 + v.ofLp.2 - (v.ofLp.1 - v.ofLp.2) = (2:ℂ) • v.ofLp.2 by
      rw [two_smul]; abel,
    smul_smul,smul_smul,one_div,inv_mul_cancel₀ (by norm_num : (2:ℂ) ≠ 0),one_smul,one_smul]
  rfl

def hadamard : Gate (Ports E) where
  toFun := split
  invFun := split
  left_inv := split_twice
  right_inv := split_twice
  map_add' x y := by
    change join (coin • ((x.ofLp.1+y.ofLp.1) + (x.ofLp.2+y.ofLp.2)))
      (coin • ((x.ofLp.1+y.ofLp.1) - (x.ofLp.2+y.ofLp.2))) = _
    rw [add_add_add_comm,add_sub_add_comm,smul_add,smul_add coin (_ - _)]
    rfl
  map_smul' c x := by
    change join (coin • (c • x.ofLp.1 + c • x.ofLp.2))
      (coin • (c • x.ofLp.1 - c • x.ofLp.2)) = _
    rw [← smul_add,← smul_sub,smul_comm coin c,smul_comm coin c]
    rfl
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖split x‖^2 = _
    rw [split,join_sq,norm_smul,norm_smul,mul_pow,mul_pow,coin_norm,
      WithLp.prod_norm_sq_eq_of_L2]
    change 1/2 * ‖x.ofLp.1+x.ofLp.2‖^2 + 1/2 * ‖x.ofLp.1-x.ofLp.2‖^2 =
      ‖x.ofLp.1‖^2 + ‖x.ofLp.2‖^2
    linarith only [parallelogram_law_with_norm ℂ x.ofLp.1 x.ofLp.2]

def phase (z : ℂ) (hz : ‖z‖ = 1) : Gate E where
  toFun x := z • x
  invFun x := z⁻¹ • x
  left_inv _ := inv_smul_smul₀ (norm_ne_zero_iff.mp (by rw [hz]; norm_num)) _
  right_inv _ := smul_inv_smul₀ (norm_ne_zero_iff.mp (by rw [hz]; norm_num)) _
  map_add' _ _ := smul_add _ _ _
  map_smul' c x := smul_comm z c x
  norm_map' x := by change ‖z • x‖ = _; rw [norm_smul,hz,one_mul]

def parallel (U V : Gate E) : Gate (Ports E) where
  toFun x := join (U x.ofLp.1) (V x.ofLp.2)
  invFun x := join (U.symm x.ofLp.1) (V.symm x.ofLp.2)
  left_inv x := by
    change join (U.symm (U x.ofLp.1)) (V.symm (V x.ofLp.2)) = _
    rw [U.symm_apply_apply,V.symm_apply_apply]; rfl
  right_inv x := by
    change join (U (U.symm x.ofLp.1)) (V (V.symm x.ofLp.2)) = _
    rw [U.apply_symm_apply,V.apply_symm_apply]; rfl
  map_add' x y := by
    change join (U (x.ofLp.1+y.ofLp.1)) (V (x.ofLp.2+y.ofLp.2)) = _
    rw [map_add,map_add]; rfl
  map_smul' c x := by
    change join (U (c • x.ofLp.1)) (V (c • x.ofLp.2)) = _
    rw [map_smul,map_smul]; rfl
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖join (U x.ofLp.1) (V x.ofLp.2)‖^2 = _
    rw [join_sq,U.norm_map,V.norm_map,WithLp.prod_norm_sq_eq_of_L2]
    rfl

/-- The preparation occupies only port zero. The whole premeasurement is unitary. -/
def circuit (U V : Gate E) : Gate (Ports E) :=
  (hadamard.trans (parallel U V)).trans hadamard

theorem circuit_formula (U V : Gate E) (x : E) :
    circuit U V (join x 0) = join ((1/2:ℂ) • (U x + V x)) ((1/2:ℂ) • (U x - V x)) := by
  change split (join (U (coin • (x+0))) (V (coin • (x-0)))) = _
  rw [split_join,add_zero,sub_zero,map_smul,map_smul,← smul_add,← smul_sub,smul_smul,
    smul_smul,coin_prod]

/-- Port energies, without any conditioning on success. -/
def plus (U V : Gate E) (x : E) : ℝ := ‖(circuit U V (join x 0)).ofLp.1‖^2
def minus (U V : Gate E) (x : E) : ℝ := ‖(circuit U V (join x 0)).ofLp.2‖^2

theorem total (U V : Gate E) (x : E) : plus U V x + minus U V x = ‖x‖^2 := by
  refine Eq.trans (WithLp.prod_norm_sq_eq_of_L2 (circuit U V (join x 0))).symm ?_
  rw [LinearIsometryEquiv.norm_map,join_sq,norm_zero]
  norm_num

theorem difference (U V : Gate E) (x : E) :
    plus U V x - minus U V x = (⟪U x,V x⟫_ℂ).re := by
  rw [plus,minus,circuit_formula]
  change ‖(1/2:ℂ) • (U x + V x)‖^2 - ‖(1/2:ℂ) • (U x - V x)‖^2 = _
  rw [norm_smul,norm_smul,mul_pow,mul_pow,norm_add_sq (𝕜:=ℂ),norm_sub_sq (𝕜:=ℂ)]
  norm_num
  ring

#print axioms hadamard
#print axioms circuit_formula
#print axioms total
#print axioms difference
end ADM.Slice.Pointer
