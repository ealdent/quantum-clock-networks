import SliceLocalSlopeAutoOrientation

/-! # Slope direction singled out by a unit lapse and a positive pulse -/
noncomputable section
namespace ADM.Slice.Local.Slope
open Pair Filter
open LocalWeight (Dom Fixed oneGen pulseGen one_congr)
open Sample.Binary (weights site probe inclined inclined_jet inclined_good inclined_origin
  response pulse_slope coord)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1600000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {F : Bool → Frame} {i₀ : Bool} {R A : Surface} {h : ℝ} {Q B : Jet → Op E}
  {k : Fin 3} {K L : Module.End ℂ (Dom F i₀ E)}
  {m : V →L[ℝ] ℝ} {v : E} {Φ Ψ : Dom F i₀ E}
open scoped InnerProductSpace
variable {z : Jet} {f g : Frame}

def tilt (f : Frame) (z : Jet) (l : Cov) : Jet :=
  (0, l.smulRight (f.n z))

/-- Derivative on one fixed fiber vector. No derivative of an operator
in the operator norm is used. -/
def velocity (Q : Jet → Op E) (f : Frame) (z : Jet) (l : Cov) (v : E) : E :=
  fderiv ℝ (fun w => Q w v) z (tilt f z l)

def tilted (F : Bool → Frame) (Q : Jet → Op E) (z : Jet) (l : Cov) (v : E) : E :=
  Q z (velocity Q (F false) z l v) + (1 - Q z : Op E) (velocity Q (F true) z l v)

def advance (f : Frame) (k : Fin 3) (R : Surface) : Surface :=
  (1:ℝ) • deform f (Symbol.pulse (k,false)) 0 R + (-2:ℝ) • deform f 1 0 R

theorem advance_eq (f : Frame) (k : Fin 3) (R : Surface) :
    advance f k R = fun x => (Symbol.pulse (k,false) x - 2) • deform f 1 0 R x := by
  funext x
  simp [advance,deform,add_smul,sub_eq_add_neg]

theorem advance_zero (f : Frame) (k : Fin 3) (R : Surface) :
    advance f k R 0 = 0 := by
  simp [advance_eq,Symbol.pulse]

theorem advance_reg (hg : Good (Multi.chart F i₀) site R) (i : Bool) (k : Fin 3) :
    Regular site V (advance (F i) k R) := by
  have hd := (Multi.point F i₀ i (regular_pulse site (k,false)) (regular_zero site)).regular hg
  have he := (Multi.point F i₀ i (regular_one site) (regular_zero site)).regular hg
  intro x hx
  filter_upwards [hd x hx,he x hx] with y hy hy'
  exact (hy.const_smul (1:ℝ)).add (hy'.const_smul (-2:ℝ))

theorem advance_jet (hg : Good (Multi.chart F i₀) site R) (i : Bool) (k : Fin 3) :
    jet (advance (F i) k R) 0 = tilt (F i) (jet R 0) (coord k) := by
  have h₀ : (0:X) ∈ site := by simp [site]
  have he := (Multi.point F i₀ i (regular_one site) (regular_zero site)).regular hg
  have hd := (((regular_pulse site (k,false)).smoothAt h₀).differentiableAt
    (by simp)).hasFDerivAt.sub_const 2
  have hv := hd.fun_smul ((he.smoothAt h₀).differentiableAt (by simp)).hasFDerivAt
  rw [jet,advance_zero,advance_eq,hv.fderiv,pulse_slope]
  simp [tilt,Symbol.pulse,deform]

/-- The pulse minus twice the unit generator differentiates precisely
along the event-preserving deformation above. -/
theorem branch_advance (hg : Good (Multi.chart F i₀) site R) (i : Bool)
    (h : ℝ) (k : Fin 3) (Ψ : Dom F i₀ E) :
    (Multi.branch F i₀ E i h (regular_pulse site (k,false)) (regular_zero site) Ψ).val R -
       (2:ℂ) • (Auto.field F i₀ E i h Ψ).val R =
      (-Complex.I * (h:ℂ)) • vary Ψ.val R (advance (F i) k R) := by
  have hd := (Multi.point F i₀ i (regular_pulse site (k,false)) (regular_zero site)).regular hg
  have he := (Multi.point F i₀ i (regular_one site) (regular_zero site)).regular hg
  have hf : Test (Multi.chart F i₀) site Ψ.val := Ψ.property
  change (-Complex.I * (h:ℂ)) •
    delta (Multi.chart F i₀) site (deform (F i) (Symbol.pulse (k,false)) 0) Ψ.val R -
    (2:ℂ) • (-Complex.I * (h:ℂ)) • delta (Multi.chart F i₀) site (deform (F i) 1 0) Ψ.val R = _
  rw [delta_at hg,delta_at hg,advance,hf.linear hg hd he 1 (-2),one_smul,neg_smul,
    ← sub_eq_add_neg,smul_sub]
  simp only [two_smul,smul_add]

#print axioms advance_jet
#print axioms branch_advance
end ADM.Slice.Local.Slope
