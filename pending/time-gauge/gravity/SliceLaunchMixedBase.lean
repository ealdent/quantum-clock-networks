import SliceMultiProbe

/-! # The ordered quadratic action on a linear coordinate probe -/
noncomputable section
namespace ADM.Slice.Multi
open Filter Pair Sample Deformation
open Sample.Binary (probe cross mixed_normal)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1600000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {S : Finset X} {x : X} {A : Surface} {N M : X → ℝ}
  {f g : Frame} {U W : Surface → Surface}

/-- A single ordered product. The derivative of the inner field W is
taken in the outer direction U. The centered linear readout has zero
second differential, before antisymmetrization. -/
theorem ordered_probe (h : ℝ) (hu : Direction f S U) (hw : Direction f S W)
    (hg : Good f S A) (hx : x ∈ S) (m : V →L[ℝ] ℝ) (ψ : E) :
    (((generator E h hu * generator E h hw) (probe f A hx m ψ)).val A) =
    -((h:ℂ)^2 • (m (changeAlong W U A x) • ψ)) := by
  let F : Surface → E := fun R => reading A x m R • ψ
  have hf : Test f S F := (probe f A hx m ψ).property
  have hv {B : Surface} (hb : Good f S B) {d : Surface} (hd : Regular S V d) :
      vary F B d = m (d x) • ψ := by
    unfold F
    rw [vary_coord (Test.const f S ψ) hb A hx m hd]
    simp [vary,deriv_const']
  have hl := Plot.line hg.regular (hw.regular hg) 0
  have hz : Good f S (line A (W A) 0) := by simpa using hg
  have he : (fun r => vary F (line A (W A) r) (U A)) =ᶠ[𝓝 0]
      (fun _ => m (U A x) • ψ) :=
    (hl.eventually_good hz).mono fun _ hb => hv hb (hu.regular hg)
  let c := -Complex.I * (h:ℂ)
  have hc : c*c = -(h:ℂ)^2 := by
    calc
      _ = Complex.I^2 * (h:ℂ)^2 := by unfold c; ring
      _ = _ := by rw [Complex.I_sq]; ring
  simp only [generator,Module.End.mul_apply,LinearMap.smul_apply,map_smul]
  change c • c • delta f S U (delta f S W F) A = _
  rw [hf.double hu hw hg,he.deriv_eq,deriv_const',zero_add,hv hg (hw.change hu hg),
    smul_smul,hc,neg_smul]

/-- General lapse on both sides, including the horizontal jet term. -/
theorem mixed_normal_change (he : ContDiffAt ℝ ∞ A x)
    (hf : jet A x ∈ f.dom) (hg : jet A x ∈ g.dom)
    (N : X → ℝ) (hd : DifferentiableAt ℝ M x) :
    changeAlong (deform f N 0) (deform g M 0) A x =
      N x • (M x • fderiv ℝ f.n (jet A x) (jet (g.n ∘ jet A) x) +
        (jet A x).2 (cross f g (jet A x) (fderiv ℝ M x))) := by
  have h₀ : DifferentiableAt ℝ (0 : X → X) x := differentiableAt_const _
  have hj : jet (deform g M 0 A) x =
      M x • jet (g.n ∘ jet A) x + (0,(fderiv ℝ M x).smulRight (g.n (jet A x))) := by
    rw [split_jet he hg hd h₀]
    simp
  change deriv (fun r => deform f N 0 (line A (deform g M 0 A) r) x) 0 = _
  rw [(deform_line (he.differentiableAt (by simp)) hf (dDeform he hg hd h₀) N 0).deriv,
    hj,map_add,map_smul,mixed_normal hf,Pi.zero_apply,map_zero,add_zero]

#print axioms ordered_probe
#print axioms mixed_normal_change
end ADM.Slice.Multi
