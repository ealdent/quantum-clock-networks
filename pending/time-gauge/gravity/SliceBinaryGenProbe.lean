import SliceBinaryGenFactor

/-! # Mixed normal response for two different metric histories -/
noncomputable section
namespace ADM.Slice.Sample.Binary
open Pair Filter Deformation
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3900
set_option maxHeartbeats 1600000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {f g : Frame} {S : Finset X} {x : X} {A : Surface} {U W : Surface → Surface}

/-- A centered coordinate test with a prescribed constant fiber vector. -/
def probe (f : Frame) (A : Surface) (hx : x ∈ S) (m : V →L[ℝ] ℝ) (ψ : E) :
    ↥(domain f S E) :=
  ⟨fun R => reading A x m R • ψ,(Test.const f S ψ).multiply A hx m⟩

/-- For any two smooth directions the second variations cancel. The
remaining term is their geometric commutator, with coefficient +ℏ². -/
theorem probe_bracket (h : ℝ) (hu : Direction f S U) (hw : Direction f S W)
    (hg : Good f S A) (hx : x ∈ S) (m : V →L[ℝ] ℝ) (ψ : E) :
    (((generator E h hu * generator E h hw - generator E h hw * generator E h hu)
      (probe f A hx m ψ)).val A) =
    (h:ℂ)^2 • (m ((changeAlong U W A - changeAlong W U A) x) • ψ) := by
  let F : Surface → E := fun R => reading A x m R • ψ
  have hf : Test f S F := (probe f A hx m ψ).property
  let c := -Complex.I * (h:ℂ)
  have he : -(c*c) = (h:ℂ)^2 := by
    calc
      _ = -(Complex.I^2 * (h:ℂ)^2) := by unfold c; ring
      _ = _ := by rw [Complex.I_sq]; ring
  simp only [generator,LinearMap.sub_apply,Module.End.mul_apply,LinearMap.smul_apply,map_smul]
  change c • c • delta f S U (delta f S W F) A - c • c • delta f S W (delta f S U F) A = _
  rw [← smul_sub,← smul_sub,hf.commutator hu hw hg,smul_smul,smul_neg,← neg_smul,he]
  unfold F
  rw [vary_coord (Test.const f S ψ) hg A hx m ((hu.change hw hg).sub (hw.change hu hg))]
  simp only [reading,sub_self,zero_smul,zero_add]

/-- The cross term depends on the normal component of the second
history's normal in the first frame. Tangential changes do not enter. -/
def cross (f g : Frame) (z : Jet) (l : Cov) : X :=
  (-(f.g z.1 (f.n z) (g.n z))) • f.up z l

theorem mixed_normal {z : Jet} (hz : z ∈ f.dom) (g : Frame) (l : Cov) :
    fderiv ℝ f.n z (0,l.smulRight (g.n z)) = z.2 (cross f g z l) := by
  have ha : -((f.g z.1 (f.n z)).comp (l.smulRight (g.n z))) =
      (-(f.g z.1 (f.n z) (g.n z))) • l := by
    apply ContinuousLinearMap.ext
    intro y
    rw [ContinuousLinearMap.neg_apply,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRight_apply,map_smul,ContinuousLinearMap.smul_apply]
    simp only [smul_eq_mul]
    ring
  rw [f.dn_vertical hz,ha,map_smul,cross]

/-- Variation of the normal field at fixed lapse. This contribution is
antisymmetric in the two histories and cancels from the binary contrast. -/
def skew (f g : Frame) (A : Surface) (x : X) : V :=
  fderiv ℝ f.n (jet A x) (jet (g.n ∘ jet A) x) -
  fderiv ℝ g.n (jet A x) (jet (f.n ∘ jet A) x)

theorem mixed_change (he : ContDiffAt ℝ ∞ A x) (hf : jet A x ∈ f.dom)
    (hg : jet A x ∈ g.dom) {M : X → ℝ} (hd : DifferentiableAt ℝ M x) :
    (changeAlong (deform f 1 0) (deform g M 0) A -
      changeAlong (deform g M 0) (deform f 1 0) A) x =
    M x • skew f g A x + (jet A x).2 (cross f g (jet A x) (fderiv ℝ M x)) := by
  have h₀ : DifferentiableAt ℝ (0 : X → X) x := differentiableAt_const _
  have h₁ : DifferentiableAt ℝ (1 : X → ℝ) x := differentiableAt_const _
  have hj : jet (deform g M 0 A) x =
      M x • jet (g.n ∘ jet A) x + (0,(fderiv ℝ M x).smulRight (g.n (jet A x))) := by
    rw [split_jet he hg hd h₀]
    simp
  have hk : jet (deform f 1 0 A) x = jet (f.n ∘ jet A) x := by
    rw [show deform f 1 0 A = f.n ∘ jet A by funext y; simp [deform]]
  change deriv (fun r => deform f 1 0 (line A (deform g M 0 A) r) x) 0 -
      deriv (fun r => deform g M 0 (line A (deform f 1 0 A) r) x) 0 = _
  rw [(deform_line (he.differentiableAt (by simp)) hf (dDeform he hg hd h₀) 1 0).deriv,
    (deform_line (he.differentiableAt (by simp)) hg (dDeform he hf h₁ h₀) M 0).deriv,
    hj,hk,map_add,map_smul,mixed_normal hf,skew]
  simp only [Pi.one_apply,one_smul,Pi.zero_apply,map_zero,add_zero,smul_sub]
  abel

#print axioms probe_bracket
#print axioms mixed_normal
#print axioms mixed_change
end ADM.Slice.Sample.Binary
