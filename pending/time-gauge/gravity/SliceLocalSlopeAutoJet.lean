import SliceLocalSlope

/-! # First-jet test multipliers on the common smooth section domain -/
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
abbrev Sensor := Jet →L[ℝ] ℝ
variable {f g : Frame} {a : Sensor}

private theorem sensor_derivative {Y : ℝ → Surface} (h : Plot site Y 0) (a : Sensor) :
    HasDerivAt (fun t => a (jet (Y t) 0)) (a (jet (speed Y 0) 0)) 0 :=
  a.hasFDerivAt.comp_hasDerivAt 0 (jet_deriv (h.joint (x:=0) (by simp [site])))

theorem jet_measure {W : Surface → E} (hw : Test f site W) (a : Sensor) :
    Test f site (fun A => a (jet A 0) • W A) where
  smooth := by
    intro P _ _ Y p hy hg
    have h₀ : (0:X) ∈ site := by simp [site]
    have hj : ContDiffAt ℝ ∞ (fun t => jet (Y t) 0) p :=
      (hy.apply h₀).prodMk (smooth_fderiv_param (hy.joint h₀))
    exact (a.contDiff.contDiffAt.comp p hj).smul (hw.smooth hy hg)
  first := by
    intro Y Z hy hZ he hg hv
    have hg' : Good f site (Z 0) := he ▸ hg
    have d := ((sensor_derivative hy a).smul (hw.along hy hg).hasDerivAt).deriv
    have d' := ((sensor_derivative hZ a).smul (hw.along hZ hg').hasDerivAt).deriv
    have hs : speed Y 0 =ᶠ[𝓝 (0:X)] speed Z 0 := hv 0 (by simp [site])
    have hj : jet (speed Y 0) 0 = jet (speed Z 0) 0 :=
      Prod.ext hs.self_of_nhds hs.fderiv_eq
    refine d.trans (Eq.trans ?_ d'.symm)
    rw [hw.first hy hZ he hg hv,he,hj]

def measured (a : Sensor) (Φ : Dom F i₀ E) : Dom F i₀ E :=
  ⟨_,jet_measure (show Test (Multi.chart F i₀) site Φ.val from Φ.property) a⟩

theorem measured_vary (hg : Good (Multi.chart F i₀) site A) (a : Sensor)
    (Φ : Dom F i₀ E) {d : Surface} (hd : Regular site V d) :
    vary (measured a Φ).val A d = a (jet A 0) • vary Φ.val A d + a (jet d 0) • Φ.val A := by
  have hf : Test (Multi.chart F i₀) site Φ.val := Φ.property
  simpa only [line_speed,line_zero,add_comm,vary] using
    ((sensor_derivative (Plot.line hg.regular hd 0) a).smul (hf.lineHas hg hd)).deriv

/-- The first jet of the normal displacement, including its spatial derivative. -/
def normalJet (f : Frame) (A : Surface) : Jet := jet (deform f 1 0 A) 0

abbrev field (F : Bool → Frame) (i₀ : Bool) (E : Type) [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (i : Bool) (h : ℝ) :=
  Multi.branch F i₀ E i h (regular_one site) (regular_zero site)

theorem field_rule (hg : Good (Multi.chart F i₀) site A) (a : Sensor)
    (Φ : Dom F i₀ E) (i : Bool) (h : ℝ) :
    (field F i₀ E i h (measured a Φ)).val A =
      a (jet A 0) • (field F i₀ E i h Φ).val A +
        (-Complex.I * (h:ℂ)) • a (normalJet (F i) A) • Φ.val A := by
  change (-Complex.I * (h:ℂ)) •
    delta (Multi.chart F i₀) site (deform (F i) 1 0) (measured a Φ).val A =
    a (jet A 0) • (-Complex.I * (h:ℂ)) •
    delta (Multi.chart F i₀) site (deform (F i) 1 0) Φ.val A + _
  rw [delta_at hg,delta_at hg,measured_vary hg a Φ
    ((Multi.point F i₀ i (regular_one site) (regular_zero site)).regular hg),smul_add,smul_comm]
  rfl

#print axioms jet_measure
#print axioms field_rule
end Auto
end ADM.Slice.Local.Slope
