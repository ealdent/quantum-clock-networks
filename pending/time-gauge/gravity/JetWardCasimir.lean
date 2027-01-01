import JetWardLine

/-! # Algebraic vanishing for a density of weight greater than one -/
noncomputable section
namespace ADM.Quantum.JetWard.Line
open TorusSpace
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 920000

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

structure Ward (A : Line V) (U : Submodule ℝ V) (w : ℝ) (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) : Prop where
  coef : ∀ u x, x ∈ U → A.m u x ∈ U
  deriv : ∀ x, x ∈ U → A.p x ∈ U
  skew : ∀ u, Trig u → ∀ x y, x ∈ U → y ∈ U →
    B (A.rho w u x) y + B x (A.rho w u y) = 0

namespace Ward
variable {A : Line V} {U : Submodule ℝ V} {w : ℝ} {B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
  (H : Ward A U w B) {a b : R} {x y : V}
include H

theorem closed (a : R) (hx : x ∈ U) : A.rho w a x ∈ U :=
  U.add_mem (H.coef a _ (H.deriv _ hx)) (U.smul_mem w (H.coef _ _ hx))

theorem twice (ha : Trig a) (hb : Trig b) (hx : x ∈ U) (hy : y ∈ U) :
    B (A.rho w a (A.rho w b x)) y = B x (A.rho w b (A.rho w a y)) := by
  linear_combination H.skew a ha _ _ (H.closed b hx) hy - H.skew b hb _ _ hx (H.closed a hy)

theorem symmetric (hw : 1 < w) (ha : Trig a) (hb : Trig b) (hx : x ∈ U) (hy : y ∈ U) :
    B (A.m (d a*d b) x) y = B x (A.m (d a*d b) y) := by
  apply mul_left_cancel₀ (show 2*w*(w-1) ≠ 0 from by
    have hp : 0 < w := by linarith
    exact (mul_pos (mul_pos (by norm_num) hp) (sub_pos.mpr hw)).ne')
  have e (u v : V) : B ((2*w*(w-1)) • u) v = 2*w*(w-1)*B u v := by
    rw [map_smul,LinearMap.smul_apply,smul_eq_mul]
  have f (u v : V) : B u ((2*w*(w-1)) • v) = 2*w*(w-1)*B u v := by
    rw [map_smul,smul_eq_mul]
  rw [← e,← f,← A.second,← A.second]
  simp only [map_add,map_sub,LinearMap.add_apply,LinearMap.sub_apply]
  linear_combination H.twice ha hb hx hy + H.twice hb ha hx hy -
    H.twice .one (ha.mul hb) hx hy - H.twice (ha.mul hb) .one hx hy

theorem derivative (hw : 1 < w) (ha : Trig a)
    (hs : ∀ u ∈ U, ∀ v ∈ U, B (A.m a u) v = B u (A.m a v))
    (hx : x ∈ U) (hy : y ∈ U) : B (A.m (d a) x) y = 0 := by
  have h := H.skew a ha x y hx hy
  simp only [rho,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul] at h
  have l := H.skew 1 .one _ _ (H.coef a x hx) hy
  rw [rho_const,rho_const,A.diff,map_add,LinearMap.add_apply,hs x hx _ (H.deriv y hy)] at l
  have r := H.skew 1 .one _ _ hx (H.coef a y hy)
  rw [rho_const,rho_const,A.diff,map_add,← hs _ (H.deriv x hx) y hy] at r
  apply (mul_eq_zero.mp (show (2*w-1)*B (A.m (d a) x) y = 0 by
    linear_combination h + (w-1)*l - w*r)).resolve_left
  linarith

omit H in
private theorem partition :
    d (d s * d s) * d (d s * d s) + d (d s * d c) * d (d s * d c) = 1 := by
  apply eval_ext
  intro x
  have he := congrArg (eval x) (circle 0)
  change eval x (s^2 + c^2) = _ at he
  rw [map_add,map_pow,map_pow,map_one] at he
  simp only [ds,dc,d_mul,map_neg,map_mul,map_add,map_one]
  linear_combination (eval x s ^ 2 + eval x c ^ 2 + 1) * he

theorem vanish (hw : 1 < w) (hx : x ∈ U) (hy : y ∈ U) : B x y = 0 := by
  let u := d (d s * d s)
  let v := d (d s * d c)
  have hu := H.derivative hw (Trig.sin.diff.mul Trig.sin.diff)
    (fun _ hp _ hq => H.symmetric hw .sin .sin hp hq) (H.coef u _ hx) hy
  have hv := H.derivative hw (Trig.sin.diff.mul Trig.cos.diff)
    (fun _ hp _ hq => H.symmetric hw .sin .cos hp hq) (H.coef v _ hx) hy
  have e : A.m u (A.m u x) + A.m v (A.m v x) = x := by
    rw [A.mult,A.mult,← LinearMap.add_apply,← map_add,show u*u+v*v = 1 from partition,
      map_one,Module.End.one_apply]
  have g := congrArg (fun z => B z y) e
  dsimp only at g
  rw [map_add,LinearMap.add_apply,hu,hv,add_zero] at g
  exact g.symm

#print axioms symmetric
#print axioms derivative
#print axioms vanish
end Ward
end ADM.Quantum.JetWard.Line
