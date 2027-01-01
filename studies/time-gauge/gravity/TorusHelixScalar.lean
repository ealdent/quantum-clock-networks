import TorusHelixState

/-! # Exact scalar constraint with a spatially uniform trace correction -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Helix
open TorusSpace Filter Set Finset
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1300000

variable {s c : ℝ} {u : Atlas s c} {d : State} {z : Q}
  {h a b : ℝ} {A B : Tensor R} {x y : R}

def traceTerm (h a b H A B : ℝ) := h*H + 2*(a*A+b*B)
def kinetic (h a b H A B : ℝ) :=
  (h*H)^2 + 2*((a*A+b*B)^2 + (a*B+b*A)^2) - (1/2)*traceTerm h a b H A B ^ 2

def equation (h a b H A B lapseScale : ℝ) :=
  let D := h*(a^2-b^2)
  let v := Real.sqrt D
  traceTerm h a b H A B - lapseScale * (v⁻¹ * kinetic h a b H A B - v * (-(b^2)/(2*D)))

def traceEquation (c : ℝ) (x : Params) (r : ℝ) :=
  let E := Real.exp (-(2*x.1))
  equation (1-2*x.2.1.1) (1+x.2.1.1) x.2.1.2
    (E*(-2*x.2.2.1)+r) (E*x.2.2.1+r) (E*x.2.2.2) ((2/c)*Real.exp (-x.1))

theorem kin_eval (h a b H A B : ℝ) (p : Point) :
    eval p (LatticeLift.kin (screw h a b) (screw H A B) (screw H A B)) =
      kinetic h a b H A B := by
  rw [LatticeLift.kin,both_act,sym_transpose (screw_sym h a b),screw_act,screw_act,
    screw_pair,screw_pair,map_sub,map_mul,map_mul,eval_constField,eval_constField,
    show eval p (half R) = 1/2 from rfl]
  unfold kinetic traceTerm
  ring

theorem inverse_density (hq : (g z).q = screw h a b) (p : Point) :
    eval p (g z).w = (Real.sqrt (h*(a^2-b^2)))⁻¹ := by
  have he := congrArg (eval p) (g z).volume
  rw [map_mul,density hq,eval_constField,map_one] at he
  exact eq_inv_of_mul_eq_one_right he

theorem equation_eval (hq : (g z).q = screw h a b)
    (H A B lapseScale : ℝ) (p : Point) :
    eval p (LatticeChart.scalarEq z lapseScale (screw H A B)) = equation h a b H A B lapseScale := by
  rw [LatticeChart.scalarEq,map_sub,map_smul,smul_eq_mul,map_sub,map_mul,map_mul,
    scalar_value hq,density hq,inverse_density hq,hq,screw_pair,kin_eval]
  rfl

variable {y : Params}
theorem corrected (hd : Ball s u.t (lift y)) (r : ℝ) :
    Real.exp (-(2*y.1)) • u.K (lift y) + r • (delta : Tensor R) =
      screw (Real.exp (-(2*y.1))*(-2*y.2.2.1)+r) (Real.exp (-(2*y.1))*y.2.2.1+r)
        (Real.exp (-(2*y.1))*y.2.2.2) := by
  rw [free_momentum hd,← screw_delta,screw_scale,screw_scale,screw_add,mul_one,mul_zero,add_zero]

theorem traceEquation_eval (hd : Ball s u.t (lift y)) (r : ℝ) (p : Point) :
    eval p (LatticeChart.scalarEq (u.core (lift y)) ((2/c)*Real.exp (-y.1))
      (Real.exp (-(2*y.1)) • u.K (lift y) + r • (delta : Tensor R))) = traceEquation c y r := by
  rw [corrected hd,equation_eval (metric0 hd)]
  rfl

theorem traceEquation_origin (c s r : ℝ) :
    traceEquation c (origin s) r = 3*r*(1 + (Real.exp (-s)/c)*r) := by
  simp [traceEquation,origin,equation,traceTerm,kinetic]
  ring

#print axioms traceEquation_eval
#print axioms traceEquation_origin

end ADM.Quantum.TorusAtlas.Helix
