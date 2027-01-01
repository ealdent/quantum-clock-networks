import ConeUnique
import GowdyGeometryFields
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue

/-! # Exact Hamiltonian modes of the polarized Gowdy wave

Use the global characteristic solution with spatially constant data
in an auxiliary real logarithmic coordinate. Translation uniqueness
eliminates the auxiliary spatial coordinate. -/
noncomputable section
namespace ADM.Gowdy
open Set
open scoped ContDiff
set_option maxHeartbeats 950000

/-- The momentum is t times the derivative of the amplitude.
The equations are imposed on the positive half-line only. -/
structure Mode (k : ℝ) where
  q : ℝ → ℝ
  p : ℝ → ℝ
  dq : ∀ {t : ℝ}, 0 < t → HasDerivAt q (p t / t) t
  dp : ∀ {t : ℝ}, 0 < t → HasDerivAt p (-k^2 * t * q t) t

namespace LogMode
open ADM.Cone.KG

private def U (k : ℝ) (p : ℝ × ℝ) := k^2 * Real.exp p.1 ^ 2

private theorem u_smooth (k : ℝ) : ContDiff ℝ 1 (U k) := by
  unfold U
  fun_prop

private def aux (k a b : ℝ) :=
  evolution 1 (U k) (fun _ => (a : ℂ)) (fun _ => (b : ℂ))

private theorem aux_c2 (k a b : ℝ) : ContDiff ℝ 2 (aux k a b) :=
  evolution_c2 1 (u_smooth k) contDiff_const contDiff_const

private theorem aux_eq (k a b : ℝ) (p : ℝ × ℝ) :
    Cone.KG.dt (Cone.KG.dt (aux k a b)) p =
      ((1:ℝ):ℂ)^2 * Cone.KG.dx (Cone.KG.dx (aux k a b)) p - (U k p:ℂ) * aux k a b p :=
  evolution_eq one_ne_zero (u_smooth k) contDiff_const contDiff_const p

private theorem translate (k a b d : ℝ) :
    (fun p : ℝ × ℝ => aux k a b (p.1,p.2+d)) = aux k a b := by
  let f := aux k a b
  let τ := fun p : ℝ × ℝ => (p.1,p.2+d)
  have hf := aux_c2 k a b
  have hx : Cone.KG.dx (f ∘ τ) = Cone.KG.dx f ∘ τ := by
    funext p
    have h := (has_dx hf p.1 (p.2+d)).scomp p.2 ((hasDerivAt_id' p.2).add_const d)
    simpa only [Cone.KG.dx, Function.comp_def, τ, f, mul_one, one_smul,
      smul_eq_mul, Complex.real_smul, Complex.ofReal_one, one_mul] using h.deriv
  have hxx : Cone.KG.dx (Cone.KG.dx (f ∘ τ)) = Cone.KG.dx (Cone.KG.dx f) ∘ τ := by
    rw [hx]
    funext p
    have h := (has_dxx hf p.1 (p.2+d)).scomp p.2 ((hasDerivAt_id' p.2).add_const d)
    simpa only [Cone.KG.dx, Function.comp_def, τ, f, mul_one, one_smul,
      smul_eq_mul, Complex.real_smul, Complex.ofReal_one, one_mul] using h.deriv
  change f ∘ τ = _
  refine evolution_unique (f := f ∘ τ) one_ne_zero (u_smooth k)
    contDiff_const contDiff_const (hf.comp (by unfold τ; fun_prop)) ?_ ?_ ?_
  · intro p
    rw [hxx]
    exact aux_eq k a b (τ p)
  · intro x
    exact evolution_trace 1 (u_smooth k) contDiff_const contDiff_const (x+d)
  · intro x
    exact evolution_velocity one_ne_zero (u_smooth k) contDiff_const contDiff_const (x+d)

private theorem space_zero (k a b : ℝ) :
    Cone.KG.dx (aux k a b) = 0 := by
  funext p
  have h : (fun x => aux k a b (p.1,x)) = fun _ => aux k a b (p.1,0) := by
    funext x
    simpa only [zero_add] using congrFun (translate k a b x) (p.1,0)
  rw [Cone.KG.dx, h, deriv_const']
  rfl

def q (k a b s : ℝ) := (aux k a b (s,0)).re
def p (k a b s : ℝ) := (Cone.KG.dt (aux k a b) (s,0)).re

theorem first (k a b s : ℝ) : HasDerivAt (q k a b) (p k a b s) s :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (has_dt (aux_c2 k a b) s 0)

theorem second (k a b s : ℝ) :
    HasDerivAt (p k a b) (-k^2 * Real.exp s ^ 2 * q k a b s) s := by
  have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (has_dtt (aux_c2 k a b) s 0)
  have z : Cone.KG.dx (0 : Cone.Field) (s,0) = 0 := by simp [Cone.KG.dx]
  rw [aux_eq, space_zero, z, mul_zero, zero_sub] at h
  simpa only [p, q, U, Function.comp_def, Complex.reCLM_apply, Complex.neg_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, neg_mul, mul_assoc] using h

theorem initial_q (k a b : ℝ) : q k a b 0 = a := by
  rw [q, aux, evolution_trace 1 (u_smooth k) contDiff_const contDiff_const]
  rfl

theorem initial_p (k a b : ℝ) : p k a b 0 = b := by
  rw [p, aux, evolution_velocity one_ne_zero (u_smooth k) contDiff_const contDiff_const]
  rfl

end LogMode

def mode (k a b : ℝ) : Mode k where
  q t := LogMode.q k a b (Real.log t)
  p t := LogMode.p k a b (Real.log t)
  dq {t} ht := by
    simpa only [div_eq_mul_inv, Function.comp_def] using
      (LogMode.first k a b (Real.log t)).comp t (Real.hasDerivAt_log ht.ne')
  dp {t} ht := by
    have h := (LogMode.second k a b (Real.log t)).comp t (Real.hasDerivAt_log ht.ne')
    rw [Real.exp_log ht] at h
    convert h using 1
    field_simp

@[simp] theorem mode_q_one (k a b : ℝ) : (mode k a b).q 1 = a := by
  simp only [mode, Real.log_one, LogMode.initial_q]

@[simp] theorem mode_p_one (k a b : ℝ) : (mode k a b).p 1 = b := by
  simp only [mode, Real.log_one, LogMode.initial_p]

#print axioms LogMode.first
#print axioms LogMode.second
#print axioms mode
#print axioms mode_q_one
#print axioms mode_p_one
end ADM.Gowdy
