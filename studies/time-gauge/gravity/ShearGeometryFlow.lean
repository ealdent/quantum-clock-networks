import ShearGeometryProfile
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # Complete smooth shear flow and its differential on the torus -/
noncomputable section
namespace ADM.Quantum.Shear
open TorusSpace HJ
open scoped ContDiff
set_option maxHeartbeats 1020000
set_option synthInstance.maxHeartbeats 220000

def flow (P : Profile) (s : ℝ) (x : Point) := x + (s*P.g (x 2)) • axis 0

theorem flow_smooth (P : Profile) : ContDiff ℝ ∞ (fun p : ℝ × Point => flow P p.1 p.2) :=
  contDiff_snd.add ((contDiff_fst.mul
    (P.smooth.comp ((contDiff_apply ℝ ℝ (2:I)).comp contDiff_snd))).smul contDiff_const)

theorem smooth_slice (P : Profile) (s : ℝ) : ContDiff ℝ ∞ (flow P s) :=
  (flow_smooth P).comp (contDiff_const.prodMk contDiff_id)

@[simp] theorem flow_last (P : Profile) (s : ℝ) (x : Point) : flow P s x 2 = x 2 := by
  simp [flow,axis]

theorem flow_zero (P : Profile) (x : Point) : flow P 0 x = x := by simp [flow]

theorem flow_add (P : Profile) (s t : ℝ) (x : Point) :
    flow P t (flow P s x) = flow P (s+t) x := by
  rw [flow,flow_last,flow,flow,add_mul,add_smul,add_assoc]

theorem flow_period (P : Profile) (s : ℝ) (i : I) (x : Point) :
    flow P s (x + (2*Real.pi) • axis i) = flow P s x + (2*Real.pi) • axis i := by
  have k : P.g ((x + (2*Real.pi) • axis i) 2) = P.g (x 2) := by
    by_cases hi : i = 2 <;> simp [axis,hi,P.periodic _]
  rw [flow,k,flow,add_right_comm]

/-- Composition on smooth scalar fields. -/
def move (P : Profile) (s : ℝ) : R →ₗ[ℝ] R where
  toFun f := ⟨fun x => eval (flow P s x) f,(smooth f).comp (smooth_slice P s),by
    intro i x
    dsimp only
    rw [flow_period]
    exact periodic f i _⟩
  map_add' f g := by apply eval_ext; intro x; exact map_add (eval _) f g
  map_smul' r f := by apply eval_ext; intro x; exact map_smul (eval _) r f

theorem move_eval (P : Profile) (s : ℝ) (f : R) (x : Point) :
    eval x (move P s f) = eval (flow P s x) f := rfl

theorem move_mul (P : Profile) (s : ℝ) (f h : R) :
    move P s (f*h) = move P s f * move P s h := by
  apply eval_ext
  intro x
  rw [map_mul (eval x),move_eval,move_eval,move_eval,map_mul]

theorem move_zero (P : Profile) (f : R) : move P 0 f = f := by
  apply eval_ext
  intro x
  rw [move_eval,flow_zero]

theorem move_add (P : Profile) (s t : ℝ) (f : R) :
    move P s (move P t f) = move P (s+t) f := by
  apply eval_ext
  intro x
  rw [move_eval,move_eval,flow_add,move_eval]

/-- The sole off-diagonal Jacobian entry. -/
def shearRate (P : Profile) (s : ℝ) : R :=
  ⟨fun x => s*deriv P.g (x 2),
    contDiff_const.mul ((contDiff_infty_iff_deriv.mp P.smooth).2.comp
      (contDiff_apply ℝ ℝ (2:I))),by
        intro i x
        by_cases hi : i = 2 <;> simp [axis,hi,deriv_periodic P _]⟩

theorem rate_eval (P : Profile) (s : ℝ) (x : Point) :
    eval x (shearRate P s) = s*deriv P.g (x 2) := rfl

theorem rate_add (P : Profile) (s t : ℝ) :
    shearRate P (s+t) = shearRate P s + shearRate P t := by
  apply eval_ext
  intro x
  rw [map_add,rate_eval,rate_eval,rate_eval,add_mul]

theorem rate_zero (P : Profile) : shearRate P 0 = 0 := by
  apply eval_ext
  intro x
  rw [rate_eval,zero_mul,map_zero]

theorem rate_fixed (P : Profile) (s t : ℝ) :
    move P s (shearRate P t) = shearRate P t := by
  apply eval_ext
  intro x
  rw [move_eval,rate_eval,flow_last,rate_eval]

def extra (r : R) (i : I) := if i = 2 then r else 0

@[simp] theorem extra_zero (r : R) : extra r 0 = 0 := if_neg (by decide)

theorem extra_add (r t : R) (i : I) : extra (r+t) i = extra r i + extra t i := by
  by_cases h : i = 2 <;> simp [extra,h]

theorem move_extra (P : Profile) (s t : ℝ) (i : I) :
    move P s (extra (shearRate P t) i) = extra (shearRate P t) i := by
  by_cases h : i = 2 <;> simp [extra,h,rate_fixed]

/-- Every tangent vector is transported by I + r e₀ e₂ᵀ. -/
theorem flow_deriv (P : Profile) (s : ℝ) (x v : Point) :
    HasDerivAt (fun t : ℝ => flow P s (x+t • v))
      (v + (eval x (shearRate P s) * v 2) • axis 0) 0 := by
  have hg : HasDerivAt P.g (deriv P.g (x 2)) (x 2) :=
    ((contDiff_infty_iff_deriv.mp P.smooth).1 (x 2)).hasDerivAt
  have hk : HasDerivAt (fun t : ℝ => x 2 + t * v 2) (v 2) 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const (v 2)).const_add (x 2)
  have he : HasDerivAt (fun t : ℝ => P.g (x 2 + t*v 2)) (deriv P.g (x 2) * v 2) 0 := by
    have h : HasDerivAt P.g (deriv P.g (x 2)) (x 2 + (0:ℝ)*v 2) := by simpa using hg
    exact h.comp 0 hk
  rw [hasDerivAt_pi]
  intro i
  have hh := (((hasDerivAt_id' (0:ℝ)).mul_const (v i)).const_add (x i)).add
    ((he.const_mul s).mul_const (axis 0 i))
  simpa only [one_mul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,flow,rate_eval,mul_assoc] using hh

theorem basis_deriv (P : Profile) (s : ℝ) (x : Point) (i : I) :
    HasDerivAt (fun t : ℝ => flow P s (x+t • axis i))
      (axis i + eval x (extra (shearRate P s) i) • axis 0) 0 := by
  have he : eval x (extra (shearRate P s) i) = eval x (shearRate P s) * axis i 2 := by
    by_cases hi : i = 2 <;> simp [extra,axis,hi]
  rw [he]
  exact flow_deriv _ _ _ _

#print axioms flow_smooth
#print axioms flow_add
#print axioms flow_period
#print axioms flow_deriv
#print axioms basis_deriv
end ADM.Quantum.Shear
