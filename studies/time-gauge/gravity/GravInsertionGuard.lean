import GravInsertionShield

/-! # Tensor totality with arbitrary polynomial graph weights -/
noncomputable section
namespace ADM.Quantum.GravJoint.Local
open MeasureTheory Filter Polynomial GravStationary
open HalfFock.Dilation (Weighted μ WJ WJ_ae WJ_inj WJ_dense law_pos)
open scoped Topology InnerProductSpace ComplexConjugate
open Stationary (Critical)
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 2480

def guardPoly (m n : ℕ) : Bivariate := C (shield m) * (shield n).map C

theorem guard_factor (m n i j : ℕ) :
    J (guardPoly m n * (C (X^i) * (X:Bivariate)^j)) =
      tensor (WJ (shield m * X^i)) (WJ (shield n * X^j)) := by
  rw [← J_product,guardPoly,map_mul C,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X]
  ring_nf

theorem guard_total (m n : ℕ) (v : Space)
    (h0 : ∀ q : Bivariate, ⟪v,J (guardPoly m n * q)⟫_ℂ = 0) : v = 0 := by
  have hz (j : ℕ) : component (WJ (shield n * X^j)) v = 0 := by
    apply shield_total m
    intro i
    rw [component_inner,← guard_factor,h0]
  have htz : ∀ᵐ t ∂μ, ∀ j : ℕ, ⟪v t,WJ (shield n * X^j)⟫_ℂ = 0 := by
    apply ae_all_iff.mpr
    intro j
    filter_upwards [component_ae (WJ (shield n * X^j)) v,Lp.coeFn_zero ℂ 2 μ] with t h k
    rw [hz,k] at h
    rw [← inner_conj_symm,← h]
    exact map_zero _
  apply Lp.ext
  filter_upwards [htz,Lp.coeFn_zero Weighted 2 μ] with t h k
  exact (shield_total n (v t) h).trans k.symm

theorem guard_dense (m n : ℕ) :
    DenseRange (fun p => J (guardPoly m n * p)) := by
  let F : Bivariate →ₗ[ℂ] Space := J.comp (LinearMap.mulLeft ℂ (guardPoly m n))
  let K := LinearMap.range F
  have he : Kᗮ = ⊥ := by
    apply eq_bot_iff.mpr
    intro y hy
    rw [Submodule.mem_bot]
    exact guard_total m n y (fun p => (K.mem_orthogonal' y).mp hy _ ⟨p,rfl⟩)
  intro x
  change x ∈ closure (K : Set Space)
  rw [← Submodule.topologicalClosure_coe,← K.orthogonal_orthogonal_eq_closure,he,
    Submodule.bot_orthogonal_eq_top]
  exact Submodule.mem_top

theorem guard_eval (m n : ℕ) (t w : ℝ) :
    ((guardPoly m n).eval (C (w:ℂ))).eval (t:ℂ) =
      ((1+t : ℝ)^m * (1+w : ℝ)^n : ℝ) := by
  simp only [guardPoly,shield,Polynomial.map_pow,Polynomial.map_add,Polynomial.map_one,
    Polynomial.map_X,eval_mul,eval_C,eval_pow,eval_add,eval_one,eval_X,
    Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_pow]

#print axioms guard_factor
#print axioms guard_total
#print axioms guard_dense
#print axioms guard_eval
end ADM.Quantum.GravJoint.Local
