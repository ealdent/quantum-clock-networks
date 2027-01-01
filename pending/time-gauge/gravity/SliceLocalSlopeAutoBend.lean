import SliceLocalSlopeAutoJet

/-! # Quadratic bends of a spacelike embedding keep its first jet fixed -/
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
variable {z : Jet}
namespace Auto
variable {f g : Frame} {a : Sensor}

def bend (l : Cov) (e : V) (z : Jet) (x : X) : V :=
  z.1 + z.2 x + ((1/2:ℝ) * (l x * l x)) • e

theorem bend_plot (l : Cov) (e : V) (z : Jet) : Plot site (bend l e) z := by
  have hh : ContDiff ℝ ∞ (Function.uncurry (bend l e)) := by
    unfold Function.uncurry bend
    fun_prop
  exact fun _ _ => Eventually.of_forall fun _ => hh.contDiffAt

theorem bend_deriv (l : Cov) (e : V) (z : Jet) (x : X) :
    HasFDerivAt (bend l e z) (z.2 + l x • l.smulRight e) x := by
  have hd : HasFDerivAt (fun y => (1/2:ℝ) * (l y * l y)) (l x • l) x := by
    have hh := (l.hasFDerivAt (x:=x)).fun_mul l.hasFDerivAt
    convert hh.const_smul (1/2:ℝ) using 1
    module
  have hv : (l x • l).smulRight e = l x • l.smulRight e := by
    ext1 u
    simp [smul_smul]
  rw [← hv]
  exact (z.2.hasFDerivAt.const_add z.1).add (hd.smul_const e)

theorem bend_origin (l : Cov) (e : V) (z : Jet) : jet (bend l e z) 0 = z := by
  rw [jet,(bend_deriv l e z 0).fderiv]
  simp [bend]

theorem bend_jet_deriv (l : Cov) (e : V) (z : Jet) :
    HasFDerivAt (jet (bend l e z)) (z.2.prod (l.smulRight (l.smulRight e))) 0 := by
  have h₁ : HasFDerivAt (bend l e z) z.2 0 := by
    simpa only [map_zero,zero_smul,add_zero] using bend_deriv l e z 0
  have h₂ : HasFDerivAt (fderiv ℝ (bend l e z)) (l.smulRight (l.smulRight e)) 0 := by
    rw [show fderiv ℝ (bend l e z) = fun x => z.2 + l x • l.smulRight e from
      funext fun x => (bend_deriv l e z x).fderiv]
    exact (l.hasFDerivAt.smul_const (l.smulRight e)).const_add z.2
  exact h₁.prodMk h₂

theorem bend_good (hz : z ∈ f.dom) (l : Cov) (e : V) :
    Good f site (bend l e z) := by
  intro x hx
  obtain rfl : x = 0 := Finset.mem_singleton.mp hx
  have hj := (bend_jet_deriv l e z).continuousAt
  have he : jet (bend l e z) 0 ∈ f.dom := by rwa [bend_origin]
  exact ((bend_plot l e z).regular 0 (by simp [site])).and
    (hj.eventually (f.isOpen.eventually_mem he))

theorem normalJet_bend (hz : z ∈ f.dom) (l : Cov) (e : V) :
    normalJet f (bend l e z) =
      (f.n z, (fderiv ℝ f.n z).comp (z.2.prod (l.smulRight (l.smulRight e)))) := by
  have he : deform f 1 0 (bend l e z) = f.n ∘ (jet (bend l e z)) := by
    ext1 x
    simp [deform]
  have hc : HasFDerivAt f.n (fderiv ℝ f.n z) (jet (bend l e z) 0) := by
    rw [bend_origin]
    exact ((f.smoothAt hz).differentiableAt (by simp)).hasFDerivAt
  have hd := hc.comp 0 (bend_jet_deriv l e z)
  rw [normalJet,he,jet,hd.fderiv,Function.comp_apply,bend_origin]

#print axioms bend_origin
#print axioms normalJet_bend
end Auto
end ADM.Slice.Local.Slope
