import ColouredCubicFree
import WhiteCubicProjection

/-! # The massive covariance on finite real Fourier cutoffs

Each smooth field is projected onto the two real quadratures, then
multiplied by the square root of the prescribed covariance. -/
noncomputable section
namespace ADM.Quantum.HalfFock.ColouredCubic
open DensityCov.Momentum (Label cosine sine)
open TorusSpace Filter Axis WhiteCubic
open scoped Topology InnerProductSpace ComplexConjugate
open Classical
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 2400
set_option maxHeartbeats 1200000

open Oscillator.Approx

theorem cos_neg (k : Label) : cosine (-k) = cosine k := by
  apply eval_ext
  intro x
  change Real.cos (∑ i, ((-k) i:ℝ) * x i) = Real.cos (∑ i, (k i:ℝ)*x i)
  simp only [Pi.neg_apply,Int.cast_neg,neg_mul,Finset.sum_neg_distrib,Real.cos_neg]

theorem sin_neg (k : Label) : sine (-k) = -sine k := by
  apply eval_ext
  intro x
  rw [map_neg]
  change Real.sin (∑ i, ((-k) i:ℝ) * x i) = -Real.sin (∑ i, (k i:ℝ)*x i)
  simp only [Pi.neg_apply,Int.cast_neg,neg_mul,Finset.sum_neg_distrib,Real.sin_neg]

private theorem re_im (k l : Label) :
    avg (cosine l * cosine k) + avg (sine l * sine k) = (if k=l then 1 else 0) ∧
    avg (sine l * cosine k) - avg (cosine l * sine k) = 0 := by
  have h := plane_inner k l
  have a := congrArg Complex.re h
  have b := congrArg Complex.im h
  by_cases u : k = l <;>
    simp [B,kr,u,Complex.mul_re,Complex.mul_im] at a b ⊢ <;> exact ⟨a,b⟩

private theorem real_gram (k l : Label) :
    avg (cosine l * cosine k) = (if k=l then 1/2 else 0) + (if -k=l then 1/2 else 0) ∧
    avg (sine l * sine k) = (if k=l then 1/2 else 0) - (if -k=l then 1/2 else 0) ∧
    avg (cosine l * sine k) = 0 ∧ avg (sine l * cosine k) = 0 := by
  obtain ⟨a,b⟩ := re_im k l
  obtain ⟨c,d⟩ := re_im (-k) l
  have r (x y : R) : x * -y = -(x*y) := mul_neg x y
  rw [cos_neg,sin_neg,r,map_neg] at c d
  split_ifs at a c ⊢ <;> exact ⟨by linarith,by linarith,by linarith,by linarith⟩

def scale (m a : ℝ) (k : Label) := Real.sqrt (covariance m a k)

theorem scale_neg (m a : ℝ) (k : Label) : scale m a (-k) = scale m a k := by
  simp only [scale,covariance,omega,Pi.neg_apply,Int.cast_neg,neg_sq]

theorem level_neg (k : Label) : level (-k) = level k := by
  simp only [level,radius,Pi.neg_apply,Int.natAbs_neg]

private def rank (f g : R) : R →ₗ[ℝ] R where
  toFun x := avg (f*x) • g
  map_add' x y := by rw [mul_add,map_add,add_smul]
  map_smul' c x := by rw [mul_smul_comm,map_smul,smul_eq_mul,smul_smul]; rfl

def filterMode (m a : ℝ) (l : Label) : R →ₗ[ℝ] R :=
  rank (cosine l) (scale m a l • cosine l) + rank (sine l) (scale m a l • sine l)

def colour (m a : ℝ) (n : ℕ) : R →ₗ[ℝ] R := ∑ l ∈ cap n, filterMode m a l

theorem colour_cyl (m a : ℝ) (n : ℕ) : Cyl (colour m a n) := by
  unfold colour
  induction cap n using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact .const 0
  | @insert l s h ih =>
    rw [Finset.sum_insert h]
    exact .add (.add (.step (cosine l) (.const (scale m a l • cosine l)))
      (.step (sine l) (.const (scale m a l • sine l)))) ih

theorem colour_cos (m a : ℝ) (n : ℕ) {k : Label} (hk : level k ≤ n) :
    colour m a n (cosine k) = scale m a k • cosine k := by
  have hu := mem_cap (k:=-k) (n:=n) (by rw [level_neg]; exact hk)
  rw [colour,LinearMap.sum_apply]
  simp only [filterMode,LinearMap.add_apply,rank,LinearMap.coe_mk,AddHom.coe_mk,
    (real_gram k _).1,(real_gram k _).2.2.2,zero_smul,add_zero,add_smul,ite_smul,
    Finset.sum_add_distrib,Finset.sum_ite_eq,if_pos (mem_cap hk),if_pos hu,scale_neg,cos_neg]
  rw [←add_smul,show (1/2:ℝ)+1/2=1 by norm_num,one_smul]

theorem colour_sin (m a : ℝ) (n : ℕ) {k : Label} (hk : level k ≤ n) :
    colour m a n (sine k) = scale m a k • sine k := by
  have hu := mem_cap (k:=-k) (n:=n) (by rw [level_neg]; exact hk)
  rw [colour,LinearMap.sum_apply]
  simp only [filterMode,LinearMap.add_apply,rank,LinearMap.coe_mk,AddHom.coe_mk,
    (real_gram k _).2.1,(real_gram k _).2.2.1,zero_smul,zero_add,sub_smul,ite_smul,
    Finset.sum_sub_distrib,Finset.sum_ite_eq,if_pos (mem_cap hk),if_pos hu,scale_neg,sin_neg,
    smul_neg,sub_neg_eq_add]
  rw [←add_smul,show (1/2:ℝ)+1/2=1 by norm_num,one_smul]

#print axioms colour_cyl
#print axioms colour_cos
#print axioms colour_sin
end ADM.Quantum.HalfFock.ColouredCubic
