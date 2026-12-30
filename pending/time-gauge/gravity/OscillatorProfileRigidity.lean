import OscillatorProfileClassification

/-! # Joint local-clock and spatial equations with no compensating sector -/
noncomputable section
namespace ADM.Quantum.HalfFock.Oscillator.Profile
open TorusSpace Filter Axis
open scoped InnerProductSpace ComplexConjugate Topology ContDiff
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 2200


variable {m c : ℝ} {σ : R} {Ψ : R → Space}

/-- The spatial equation at one section with the reference and all other
degrees of freedom held fixed. Here D is symmetric on the test core. -/
def CovariantAt (Ψ : R → Space) (σ : R) : Prop :=
  ∀ X p, HasDerivAt (fun t : ℝ => ⟪embed p,Ψ (σ + t • transport X σ)⟫_ℂ)
    ((-Complex.I) * ⟪embed (D X p),Ψ σ⟫_ℂ) 0

theorem Solution.covariant_iff (u : Solution m c Ψ) (hσ : Positive σ) :
    CovariantAt Ψ σ ↔ ∀ X p, ⟪embed (spatialTest X m c σ p),Ψ σ⟫_ℂ = 0 := by
  have e (X : Vec R) (p : P) :
      ⟪embed (spatialTest X m c σ p),Ψ σ⟫_ℂ = 0 ↔
      (-Complex.I / (c:ℂ)) * ⟪embed (generator m (rate (transport X σ) σ) p),Ψ σ⟫_ℂ =
        (-Complex.I) * ⟪embed (D X p),Ψ σ⟫_ℂ := by
    rw [spatialTest,LinearMap.sub_apply,LinearMap.smul_apply,map_sub,map_smul,
      inner_sub_left,inner_smul_left,map_inv₀,Complex.conj_ofReal,sub_eq_zero,
      div_eq_mul_inv,mul_assoc,mul_right_inj' (neg_ne_zero.mpr Complex.I_ne_zero),eq_comm]
  constructor
  · intro h X p
    exact (e X p).mpr ((u.weak σ hσ (transport X σ) p).unique (h X p))
  · intro h X p
    rw [←(e X p).mp (h X p)]
    exact u.weak σ hσ _ _

theorem fixed_vector (hm : m ≠ 0) (hc : c ≠ 0) (hσ : Positive σ)
    {ψ : Space} (h : ∀ X p, ⟪embed (spatialTest X m c σ p),ψ⟫_ℂ = 0) :
    ψ = ⟪embed 1,ψ⟫_ℂ • embed 1 := by
  let J := (innerSL ℂ ψ).toLinearMap.comp embed
  have hj : ∀ X p, J (spatialTest X m c σ p) = 0 := by
    intro X p
    change ⟪ψ,embed (spatialTest X m c σ p)⟫_ℂ = 0
    rw [←inner_conj_symm, h, map_zero]
  apply test_ext
  intro p
  have b := (Fixed.classification hm hc hσ J).mp hj p
  change ⟪ψ,embed p⟫_ℂ = form 1 p • ⟪ψ,embed 1⟫_ℂ at b
  rw [inner_smul_right,←inner_conj_symm (embed p) ψ,b,smul_eq_mul,map_mul,form_conj,
    inner_conj_symm,embed_inner p 1,mul_comm]

theorem state_vacuum (m c : ℝ) (σ₀ σ : R) (z : ℂ) :
    state m c σ₀ σ (z • embed 1) = z • embed 1 := by
  rw [map_smul,state_core,Fixed.core_one]

/-- A single spatial constraint family at one positive section suffices
for the whole transported state to be a multiple of the vacuum. -/
theorem Solution.rigid (u : Solution m c Ψ) (hm : m ≠ 0) (hσ : Positive σ)
    (h : CovariantAt Ψ σ) {τ : R} (hτ : Positive τ) :
    Ψ τ = ⟪embed 1,Ψ σ⟫_ℂ • embed 1 := by
  rw [u.propagate hσ hτ]
  exact (congrArg (state m c σ τ) (fixed_vector hm u.speed hσ
    ((u.covariant_iff hσ).mp h))).trans (state_vacuum m c σ τ _)

theorem Solution.joint_iff (u : Solution m c Ψ) (hm : m ≠ 0) (hσ : Positive σ) :
    CovariantAt Ψ σ ↔ ∃ z : ℂ, ∀ τ, Positive τ → Ψ τ = z • embed 1 := by
  constructor
  · intro h
    exact ⟨_,fun _ hτ => u.rigid hm hσ h hτ⟩
  · rintro ⟨z,e⟩
    apply (u.covariant_iff hσ).mpr
    intro X p
    rw [e σ hσ,inner_smul_right,←inner_conj_symm (embed (spatialTest X m c σ p)) (embed 1),
      embed_inner, Fixed.vacuum_spatial,map_zero,mul_zero]

/-- Existence on the whole completed space and rigidity with spatial
covariance are separate statements. This supplies the sharp converse. -/
theorem vacuum_solution (m : ℝ) (hc : c ≠ 0) (z : ℂ) :
    Solution m c (fun _ => z • embed 1) ∧ ∀ σ, CovariantAt (fun _ => z • embed 1) σ := by
  constructor
  · simpa only [state_vacuum] using state_solution m hc 1 (z • embed 1)
  · intro σ X p
    rw [inner_smul_right,symmetric_D,D_one,map_zero,inner_zero_right,mul_zero,mul_zero]
    exact hasDerivAt_const _ _

#print axioms Solution.covariant_iff
#print axioms fixed_vector
#print axioms Solution.rigid
#print axioms Solution.joint_iff
#print axioms vacuum_solution
end ADM.Quantum.HalfFock.Oscillator.Profile
