import ModularTime.BandEvolution

noncomputable section
namespace ModularTime.Alarm
open MeasureTheory Set Real Filter
open scoped Topology

open scoped InnerProductSpace ComplexConjugate
open SpectrumTest CompactlySupported CompactlySupportedContinuousMap

namespace Band
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]


def fluctuation (A : Device E) := A.v - (A.p:ℂ) • A.g

omit [CompleteSpace E] in
theorem prepares (A : Device E) : ⟪A.g,A.v⟫_ℂ = A.p := by
  calc
    _ = ⟪A.g,A.P A.v⟫_ℂ := by rw [A.same]
    _ = ⟪A.v,A.v⟫_ℂ := (A.sym _ _).symm
    _ = _ := by rw [Device.p,inner_self_eq_norm_sq_to_K,RCLike.ofReal_eq_complex_ofReal,
                    Complex.ofReal_pow]

omit [CompleteSpace E] in
theorem perpendicular (A : Device E) : ⟪A.g,fluctuation A⟫_ℂ = 0 := by
  rw [fluctuation,inner_sub_right,inner_smul_right,prepares,
    inner_self_eq_norm_sq_to_K,A.unit,RCLike.ofReal_one]
  ring

omit [CompleteSpace E] in
theorem restore (A : Device E) (t : ℝ) :
    ⟪A.v,A.U t A.v⟫_ℂ = (A.p:ℂ)^2 + ⟪fluctuation A,A.U t (fluctuation A)⟫_ℂ := by
  have g : ⟪A.g,A.U t (fluctuation A)⟫_ℂ = 0 := by
    rw [← A.steady t,(A.U t).inner_map_map,perpendicular]
  have h : ⟪fluctuation A,A.g⟫_ℂ = 0 := by rw [← inner_conj_symm,perpendicular,map_zero]
  have e : A.v = fluctuation A + (A.p:ℂ) • A.g := (sub_add_cancel _ _).symm
  conv_lhs => rw [e,map_add,map_smul,A.steady]
  rw [inner_add_left,inner_add_right,inner_add_right,inner_smul_right,h,
    inner_smul_left,g,inner_smul_left,inner_smul_right,
    Complex.conj_ofReal,inner_self_eq_norm_sq_to_K,A.unit,RCLike.ofReal_one]
  ring

variable {H : E →L[ℂ] E} {A : Device E}

theorem Eval.reads (F : Eval H) (s : ∀ u v, ⟪H u,v⟫_ℂ = ⟪u,H v⟫_ℂ)
    (eq : ∀ t v, HasDerivAt (fun r => A.U r v) (Complex.I • H (A.U t v)) t) :
    A.Spectral (F.law (fluctuation A)) := by
  have k (t : ℝ) : ⟪A.v,A.U t A.v⟫_ℂ = (A.p:ℂ)^2 +
      (↑(∫ x, cos (x*t) ∂F.law (fluctuation A)) +
       Complex.I*↑(∫ x, sin (x*t) ∂F.law (fluctuation A))) := by
    rw [restore,F.equal s A eq,F.correlation]
  constructor
  · intro t
    rw [k,← Complex.ofReal_pow,Complex.add_re,Complex.add_re,Complex.I_mul_re,
        Complex.ofReal_re,Complex.ofReal_re,Complex.ofReal_im,neg_zero,add_zero]
    rfl
  intro t
  rw [k,← Complex.ofReal_pow,Complex.add_im,Complex.add_im,Complex.I_mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.ofReal_im,zero_add,zero_add]
  rfl

omit [CompleteSpace E] in
theorem nontrivial (A : Device E) : Nontrivial E := by
  refine ⟨A.g,0,?_⟩
  intro g
  have y := A.unit
  rw [g,norm_zero] at y
  norm_num at y

theorem GroundBand.rep (h : GroundBand A) : ∃ μ : Measure ℝ,
    IsFiniteMeasure μ ∧ InBand μ ∧ A.Spectral μ := by
  haveI := nontrivial A
  obtain ⟨H,s,y,z,_,_,eq⟩ := h
  let F := calculus s y z
  exact ⟨F.law (fluctuation A),inferInstance,F.law_band _,F.reads s eq⟩

end Band
end ModularTime.Alarm

