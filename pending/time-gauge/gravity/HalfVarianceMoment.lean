import HalfUnitary

/-! # Scaled positive moments on one residual real half-density -/
noncomputable section
namespace ADM.Quantum.HalfFock.Variance
open TorusSpace
open scoped ComplexConjugate
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 210000

private theorem rescale_mem (a : ℝ) (p : P) :
    (fun h => p.val (a • h)) ∈ polys := by
  induction p using polys_induction with
  | constant z => exact constant_mem z
  | add p q ih ik => exact polys.add_mem ih ik
  | step f p ih =>
    have e : (fun h => B f (a • h)) = B (a • f) := by
      funext h
      rw [B_smul,B_symm (a • f),B_smul,B_symm]
    change (fun h => B f (a • h)) * (fun h => p.val (a • h)) ∈ polys
    rw [e]
    exact polys.mul_mem (B_mem _) ih

def rescale (a : ℝ) : P →ₐ[ℂ] P where
  toFun p := ⟨_,rescale_mem a p⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

theorem rescale_val (a : ℝ) (p : P) (h : R) : (rescale a p).val h = p.val (a • h) := rfl
theorem rescale_lit (a : ℝ) (z : ℂ) : rescale a (lit z) = lit z := rfl
theorem rescale_adj (a : ℝ) (p : P) : rescale a (adj p) = adj (rescale a p) := rfl
theorem rescale_field (a : ℝ) (f : R) : rescale a (field f) = (a:ℂ) • field f :=
  HalfFock.ext fun h => B_smul f h a

theorem rescale_D (a : ℝ) (X : Vec R) (p : P) :
    rescale a (D X p) = D X (rescale a p) := by
  induction p using polys_induction with
  | constant z => rw [rescale_lit,D_lit,map_zero]
  | add p q ih ik => rw [map_add,map_add,ih,ik,map_add,map_add]
  | step f p ih =>
    rw [D_mul,map_mul,map_add,map_mul,map_mul,ih,D_mul,D_field,map_smul,
      rescale_field,rescale_field,map_smul,D_field,smul_comm]

theorem d_rescale (a : ℝ) (f : R) (p : P) :
    d f (rescale a p) = (a:ℂ) • rescale a (d f p) := by
  induction p using polys_induction with
  | constant z => rw [rescale_lit,d_lit,map_zero,smul_zero]
  | add p q ih ik => rw [map_add,map_add,ih,ik,map_add,map_add,smul_add]
  | step g p ih =>
    rw [map_mul,d_mul,ih,d_step,map_add,map_smul,map_mul,rescale_field,
      map_smul,d_field,smul_mul_assoc,lit_mul,smul_add,mul_smul_comm]

def moment (a : ℝ) : P →ₗ[ℂ] ℂ := expect.comp (rescale a).toLinearMap
theorem moment_apply (a : ℝ) (p : P) : moment a p = expect (rescale a p) := rfl

theorem moment_one (a : ℝ) : moment a 1 = 1 := expect_one
theorem moment_lit (a : ℝ) (z : ℂ) : moment a (lit z) = z := expect_lit z
theorem moment_adj (a : ℝ) (p : P) : moment a (adj p) = conj (moment a p) := by
  rw [moment_apply,rescale_adj,expect_adj,moment_apply]
theorem moment_nonneg (a : ℝ) (p : P) (hp : ∀ h, 0 ≤ (p.val h).re) :
    0 ≤ (moment a p).re := expect_nonneg (rescale a p) (fun h => hp (a • h))

theorem moment_sq (a : ℝ) (p : P) :
    moment a (adj p*p) = ((‖embed (rescale a p)‖^2:ℝ) : ℂ) := by
  rw [moment_apply,map_mul,rescale_adj,← form_apply,← embed_inner,inner_self_eq_norm_sq_to_K]
  rw [Complex.ofReal_pow]
  rfl

theorem moment_D (a : ℝ) (X : Vec R) (p : P) : moment a (D X p) = 0 := by
  rw [moment_apply,rescale_D,expect_D]

theorem moment_step (a : ℝ) (f : R) (p : P) :
    moment a (field f*p) = (a:ℂ)^2 * moment a (d f p) := by
  rw [moment_apply,map_mul,rescale_field,smul_mul_assoc,map_smul,stein,d_rescale,
    map_smul,smul_eq_mul,smul_eq_mul,moment_apply,pow_two,mul_assoc]

theorem moment_field (a : ℝ) (f : R) : moment a (field f) = 0 := by
  rw [moment_apply,rescale_field,map_smul,expect_field,smul_zero]

theorem moment_pair (a : ℝ) (f g : R) :
    moment a (field f*field g) = (a:ℂ)^2 * B f g := by
  rw [moment_step,d_field,moment_lit,B_symm]

#print axioms moment_one
#print axioms moment_nonneg
#print axioms moment_sq
#print axioms moment_D
#print axioms moment_step
#print axioms moment_pair
end ADM.Quantum.HalfFock.Variance
