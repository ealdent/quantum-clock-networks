import ClockFlow.ControlFunction

/-! A connected set of conserving settings joining the identity
to any particular unitary. The real coordinate interpolates phases
in the space of options. -/
noncomputable section
namespace ClockFlow.Conserving
open Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {U Q : Operator I}

def phase (t : ℝ) (z : ℂ) := Complex.exp ((t*z.arg:ℝ)*Complex.I)

def setting (U : Operator I) (t : ℝ) := cfc (phase t) U

theorem setting_start (u : U ∈ unitary (Operator I)) : setting U 0=1 := by
  rw [setting,show phase 0=1 by funext z; simp [phase]]
  exact cfc_one ℂ U (isStarNormal_of_mem_unitary u)

theorem setting_end (u : U ∈ unitary (Operator I)) : setting U 1=U := by
  have p : Set.EqOn (phase 1) id (spectrum ℂ U) := by
    intro z h
    have n : ‖z‖=1 := mem_sphere_zero_iff_norm.mp (spectrum.subset_circle_of_unitary u h)
    simpa only [n,one_mul,Complex.ofReal_one,id_eq,phase] using Complex.norm_mul_exp_arg_mul_I z
  rw [setting,cfc_congr p,cfc_id ℂ U (isStarNormal_of_mem_unitary u)]

theorem setting_valid (u : U ∈ unitary (Operator I)) (t : ℝ) :
    setting U t ∈ unitary (Operator I) := by
  have p : (fun z => star (phase t z)*phase t z) = (1 : ℂ → ℂ) := by
    funext z
    change conj (phase t z)*phase t z=1
    rw [← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,phase,
      Complex.norm_exp_ofReal_mul_I,one_pow,Complex.ofReal_one]
  have k : (setting U t)ᴴ * setting U t = 1 := by
    change star (cfc (phase t) U) * cfc (phase t) U = 1
    rw [← cfc_star,← cfc_mul _ _ U (U.finite_spectrum.continuousOn _)
      (U.finite_spectrum.continuousOn _),p,cfc_one ℂ U (isStarNormal_of_mem_unitary u)]
  exact unitary.mem_iff.mpr ⟨k,Matrix.mul_eq_one_comm.mp k⟩

theorem setting_continuous (u : U ∈ unitary (Operator I)) :
    Continuous (setting U) := by
  let F : C(ℝ × (spectrum ℂ U),ℂ) := ⟨fun x => phase x.1 x.2.val, by
    have h : Continuous (fun z : spectrum ℂ U => z.val.arg) :=
      continuous_of_discreteTopology
    exact (Complex.continuous_ofReal.comp
      (continuous_fst.mul (h.comp continuous_snd)) |>.mul continuous_const).cexp⟩
  have n := isStarNormal_of_mem_unitary u
  have w : setting U = (cfcHom (R:=ℂ) n) ∘ F.curry := by
    funext t
    rw [setting,cfc_apply _ U n (U.finite_spectrum.continuousOn _)]
    rfl
  rw [w]
  exact (cfcHom_continuous n).comp F.curry.continuous

end ClockFlow.Conserving
