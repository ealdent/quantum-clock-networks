import SliceSignedReconstructSix

/-! # Pointwise sufficiency of sharp signed normal readings -/
noncomputable section
namespace ADM.Slice.Signed
open Cone ContinuousMeter
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1600000

variable {Ω : Type} [TopologicalSpace Ω] {F : Ω → Frame} {z : Jet}

open Pair
variable (H : SmoothFamily F) (hz : z ∈ Multi.common F) (ξ₀ : Ω)

/-- At a fixed jet only the normal component of the outer label enters
the mixed variation. The factorization works for either orientation. -/
theorem normal_factor (l : Cov) (μ : V →L[ℝ] ℝ) (η ξ : Ω) :
    μ (fderiv ℝ (F ξ).n z (0,l.smulRight ((F η).n z))) =
      N F (timeForm (F ξ₀) z) z η *
        H.dN μ hz (0,l.smulRight ((F ξ₀).n z)) ξ := by
  have he := congrArg (timeForm (F ξ) z) (Cone.split (hz ξ₀) ((F η).n z))
  rw [map_add,timeForm_space (hz ξ),add_zero,map_smul,smul_eq_mul] at he
  rw [H.N_apply _ hz,H.dN_apply,Sample.Binary.mixed_normal (hz ξ),
    Sample.Binary.mixed_normal (hz ξ)]
  change μ (z.2 (timeForm (F ξ) z ((F η).n z) • (F ξ).up z l)) =
    _ * μ (z.2 (timeForm (F ξ) z ((F ξ₀).n z) • (F ξ).up z l))
  rw [← he, mul_smul,map_smul,map_smul,smul_eq_mul]

variable [CompactSpace Ω] {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {D : Readout Ω E}
    {l : Cov} {h : ℝ} {B : Surface → Op E} {𝒟 : Submodule ℂ (Surface → E)}
    {K L R : Module.End ℂ ↥𝒟} (α : Acts F D l h B 𝒟 K L R)

include H hz in
/-- A single sharp conormal reading suffices at the chosen jet for
every spatial covector, affine mark and constant fiber input. -/
theorem test_of_normal_sharp
    (hs : N F (timeForm (F ξ₀) z) z ∈ D.sharp) (μ : V →L[ℝ] ℝ) (v : E) :
    α.test z μ v = 0 := by
  let p := N F (timeForm (F ξ₀) z) z
  let u := H.dN μ hz (0,l.smulRight ((F ξ₀).n z))
  have hw (ξ : Ω) : μ (z.2 ((F ξ).up z l)) = (p*u) ξ := by
    rw [ContinuousMap.mul_apply]
    change μ (z.2 ((F ξ).up z l)) = N F (timeForm (F ξ₀) z) z ξ *
      H.dN μ hz (0,l.smulRight ((F ξ₀).n z)) ξ
    rw [← normal_factor H hz ξ₀,Sample.Binary.mixed_normal (hz ξ)]
    change μ (z.2 ((F ξ).up z l)) =
      μ (z.2 (timeForm (F ξ) z ((F ξ).n z) • (F ξ).up z l))
    rw [timeForm_normal (hz ξ),one_smul]
  have hzero : D.defect p u = 0 := sub_eq_zero.mpr (D.mem_sharp.mp hs u)
  rw [α.bracket H hz (normal_factor H hz ξ₀ l μ) hw v,hzero,
    ContinuousLinearMap.zero_apply,smul_zero]

include H hz ξ₀ in
theorem test_of_sharp
    (hs : ∀ f : C(Ω,ℝ), (∀ ξ η, ((F ξ).g z.1,(F ξ).n z) = ((F η).g z.1,(F η).n z) →
      f ξ = f η) → f ∈ D.sharp) (μ : V →L[ℝ] ℝ) (v : E) :
    α.test z μ v = 0 := by
  refine test_of_normal_sharp H hz ξ₀ α ?_ μ v
  apply hs
  intro ξ η he
  rw [H.N_apply _ hz,H.N_apply _ hz,(Prod.mk.inj he).2]

theorem test_of_sixBands (hs : SixBands D H hz ξ₀) (μ : V →L[ℝ] ℝ) (v : E) :
    α.test z μ v = 0 :=
  test_of_sharp H hz ξ₀ α ((sixBands_iff D H hz ξ₀).mp hs) μ v

#print axioms normal_factor
#print axioms test_of_normal_sharp
#print axioms test_of_sharp
#print axioms test_of_sixBands

end ADM.Slice.Signed
