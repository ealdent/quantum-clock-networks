import HJSampling
import Mathlib.Analysis.Normed.Operator.Completeness

/-! # Polarization of a positive complex quadratic seminorm

This includes the degenerate case. Continuity along each real scalar
line follows from boundedness of the additive form on the unit interval.
No pre-existing topology on the vector space is needed.
-/
noncomputable section
namespace ADM.Quantum.KernelNorm
open Set Filter
open scoped Topology ComplexConjugate
set_option maxHeartbeats 750000

structure Quadratic (V : Type) [AddCommGroup V] [Module ℂ V] where
  q : V → ℝ
  pos : ∀ x, 0 ≤ q x
  scale : ∀ c : ℂ, ∀ x, q (c • x) = ‖c‖ ^ 2 * q x
  para : ∀ x y, q (x+y) + q (x-y) = 2 * q x + 2 * q y

namespace Quadratic
variable {V : Type} [AddCommGroup V] [Module ℂ V] (a : Quadratic V)

def pair (x y : V) := (a.q (x+y) - a.q (x-y))/4

private theorem neg (x : V) : a.q (-x) = a.q x := by
  simpa using a.scale (-1) x

private theorem pair_symm (x y : V) : a.pair x y = a.pair y x := by
  unfold pair
  rw [add_comm x, ← a.neg (y-x),neg_sub]

private theorem pair_neg (x y : V) : a.pair (-x) y = -a.pair x y := by
  have e : -x + y = -(x-y) := by abel
  have g : -x - y = -(x+y) := by abel
  rw [pair,pair,e,g,a.neg,a.neg]
  ring

private theorem pair_two (x y z : V) :
    a.pair (x+y) z + a.pair (x-y) z = 2*a.pair x z := by
  have h := a.para (x+z) y
  have k := a.para (x-z) y
  rw [show x+z+y = x+y+z by abel, show x+z-y = x-y+z by abel] at h
  rw [show x-z+y = x+y-z by abel, show x-z-y = x-y-z by abel] at k
  unfold pair
  linarith

private theorem pair_add (x y z : V) :
    a.pair (x+y) z = a.pair x z + a.pair y z := by
  have h := a.pair_two y x z
  rw [add_comm y x, ← neg_sub x y, a.pair_neg] at h
  linarith only [h,a.pair_two x y z]

private theorem pair_bound (x y : V) : |a.pair x y| ≤ a.q x + a.q y := by
  unfold pair
  have h := a.para x y
  have l := a.pos (x+y)
  have r := a.pos (x-y)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

private theorem pair_real (t : ℝ) (x y : V) :
    a.pair ((t:ℂ) • x) y = t * a.pair x y := by
  let b : ℝ →+ ℝ := AddMonoidHom.mk'
    (fun r : ℝ => a.pair ((r:ℂ) • x) y) (by
      intro r s
      dsimp only
      rw [Complex.ofReal_add,add_smul,a.pair_add])
  have hb : Continuous b := by
    apply b.continuous_of_isBounded_nhds_zero (s := Icc (-1) 1)
      (Icc_mem_nhds (by norm_num) (by norm_num))
    refine (Metric.isBounded_Icc (-(a.q x + a.q y)) (a.q x + a.q y)).subset ?_
    rintro _ ⟨r,hr,rfl⟩
    apply abs_le.mp
    refine (a.pair_bound ((r:ℂ) • x) y).trans (add_le_add ?_ le_rfl)
    rw [a.scale,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    exact mul_le_of_le_one_left (a.pos x) ((sq_le_one_iff_abs_le_one _).mpr (abs_le.mpr hr))
  have h := (b.toRealLinearMap hb).map_smul t (1:ℝ)
  change a.pair ((((t • (1:ℝ)) : ℝ) : ℂ) • x) y =
    t • a.pair (((1:ℝ):ℂ) • x) y at h
  simpa only [smul_eq_mul,mul_one,Complex.ofReal_one,one_smul] using h

private theorem pair_I (x y : V) :
    a.pair (Complex.I • x) y = -a.pair x (Complex.I • y) := by
  have e (w : V) : a.q (Complex.I • w) = a.q w := by simp [a.scale]
  have u := e (x - Complex.I • y)
  have v := e (x + Complex.I • y)
  rw [smul_sub,smul_smul,Complex.I_mul_I,neg_one_smul,sub_neg_eq_add] at u
  rw [smul_add,smul_smul,Complex.I_mul_I,neg_one_smul,← sub_eq_add_neg] at v
  unfold pair
  linarith

def form (x y : V) : ℂ := (a.pair x y:ℂ) + Complex.I * a.pair (Complex.I • x) y

private theorem pair_scale (c : ℂ) (x y : V) :
    a.pair (c • x) y = c.re * a.pair x y + c.im * a.pair (Complex.I • x) y := by
  have e : c • x = (c.re:ℂ) • x + (c.im:ℂ) • (Complex.I • x) := by
    rw [smul_smul,← add_smul,Complex.re_add_im]
  rw [e,a.pair_add,a.pair_real,a.pair_real]

theorem form_scale (c : ℂ) (x y : V) :
    a.form (c • x) y = conj c * a.form x y := by
  unfold form
  rw [a.pair_scale c,smul_comm Complex.I c, a.pair_scale c,smul_smul,Complex.I_mul_I,
    neg_one_smul,a.pair_neg]
  apply Complex.ext <;> simp

theorem form_self (x : V) : (a.form x x).re = a.q x := by
  have h : a.q 0 = 0 := by simpa using a.scale 0 x
  have p := a.para x x
  rw [sub_self,h] at p
  simp only [form,Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,
    Complex.I_im,Complex.ofReal_im,zero_mul,mul_zero,sub_zero,add_zero]
  rw [pair,sub_self,h]
  linarith

def core : PreInnerProductSpace.Core ℂ V where
  inner := a.form
  conj_inner_symm x y := by
    unfold form
    rw [a.pair_symm y x, a.pair_I y x, a.pair_symm y (Complex.I • x)]
    simp
  re_inner_nonneg x := by
    change 0 ≤ (a.form x x).re
    rw [a.form_self]
    exact a.pos x
  add_left x y z := by
    unfold form
    rw [a.pair_add,smul_add,a.pair_add]
    simp only [Complex.ofReal_add]
    ring
  smul_left x y c := a.form_scale c x y

#print axioms form_scale
#print axioms core
end Quadratic
end ADM.Quantum.KernelNorm
