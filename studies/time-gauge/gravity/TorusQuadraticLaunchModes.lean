import TorusOccupationBounds
/-! Uniform coordinate moments under a total particle cutoff. -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic
open Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate
open AntiWick (Fock basis basis_left)
open AntiWick.Infinite (AllMode AllOcc Space neutral analyze law)
open AntiWick.Infinite.Occupation (ParticleCap fock_mass raised raised_sq raised_analyze_ae)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {x : Space} {N : ℕ}

/-- Raising a single mode preserves a particle cap with one extra particle,
including for states with infinite momentum support. -/
theorem raise_cap (hc : ParticleCap x N) (i : AllMode) :
    ∃ y : Space, ParticleCap y (N+1) ∧ ‖y‖^2 ≤ ((N:ℝ)+1)*‖x‖^2 ∧
      ∀ᵐ z ∂law AllMode, analyze AllMode y z = conj (z i) * analyze AllMode x z := by
  have hb (μ : AllOcc) : ‖raised i x μ‖^2 ≤ ((N:ℝ)+1) * ‖x μ‖^2 := by
    rw [raised_sq, add_mul, one_mul, add_comm]
    by_cases hz : x μ = 0
    · simp [hz]
    have he : (μ.count i : ℝ) ≤ N := Nat.cast_le.mpr ((Multiset.count_le_card i μ).trans (hc μ hz))
    linarith only [mul_le_mul_of_nonneg_right he (sq_nonneg ‖x μ‖)]
  have h := Summable.of_nonneg_of_le (fun μ => sq_nonneg _) hb
    ((fock_mass x).summable.mul_left _)
  let v : Space := ⟨raised i x,memℓp_gen (by simpa using h)⟩
  have ho : Orthonormal ℂ (fun μ => basis AllMode (i ::ₘ μ)) :=
    (basis AllMode).orthonormal.comp (fun μ => i ::ₘ μ) fun _ _ => (Multiset.cons_inj_right i).mp
  let y := ho.orthogonalFamily.linearIsometry v
  have hy : HasSum (fun μ => raised i x μ • basis AllMode (i ::ₘ μ)) y :=
    ho.orthogonalFamily.hasSum_linearIsometry v
  refine ⟨y,?_,?_,?_⟩
  · intro ν hν
    by_contra! hN
    apply hν
    rw [← basis_left]
    have hz := (innerSL ℂ (basis AllMode ν)).hasSum hy
    refine hz.unique (hasSum_zero.congr_fun ?_)
    intro μ
    simp only [innerSL_apply,inner_smul_right,orthonormal_iff_ite.mp (basis AllMode).orthonormal]
    by_cases hνμ : ν = i ::ₘ μ
    · have hxμ : x μ = 0 := by
        by_contra hnx
        rw [hνμ,Multiset.card_cons] at hN
        exact (not_le.mpr hN) (Nat.succ_le_succ (hc μ hnx))
      simp [raised,hxμ]
    simp [hνμ]
  · rw [show ‖y‖ = ‖v‖ from ho.orthogonalFamily.linearIsometry.norm_map v]
    exact hasSum_le hb (fock_mass v) ((fock_mass x).mul_left _)
  · letI := AntiWick.Infinite.allMode_countable
    apply raised_analyze_ae
    exact ((analyze AllMode).toContinuousLinearMap.hasSum hy).congr_fun fun μ => by
      simp only [LinearIsometry.coe_toContinuousLinearMap,map_smul,AntiWick.Infinite.analyze_basis]

theorem launch_fourth (hc : ParticleCap x N) (i : AllMode) :
    Integrable (fun z => ‖z i‖^4 * ‖analyze AllMode x z‖^2) (law AllMode) ∧
    (∫ z, ‖z i‖^4 * ‖analyze AllMode x z‖^2 ∂law AllMode) ≤
      ((N:ℝ)+2)^2 * ‖x‖^2 := by
  obtain ⟨v,hv,hv',hev⟩ := raise_cap hc i
  obtain ⟨w,_,hw,hew⟩ := raise_cap hv i
  have he : (fun z => ‖analyze AllMode w z‖^2) =ᵐ[law AllMode]
      (fun z => ‖z i‖^4 * ‖analyze AllMode x z‖^2) := by
    filter_upwards [hev,hew] with z hz hz'
    rw [hz',hz,norm_mul,norm_mul,Complex.norm_conj]
    ring
  have hi := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (analyze AllMode w))).mp
    (Lp.memLp (analyze AllMode w))
  refine ⟨hi.congr he,?_⟩
  rw [integral_congr_ae he.symm,AntiWick.Infinite.resolution_sq]
  refine hw.trans ?_
  rw [Nat.cast_add,Nat.cast_one,add_assoc,one_add_one_eq_two,sq ((N:ℝ)+2), mul_assoc]
  exact mul_le_mul_of_nonneg_left (hv'.trans (mul_le_mul_of_nonneg_right
    (by linarith) (sq_nonneg _))) (by positivity)

#print axioms raise_cap
#print axioms launch_fourth

end ADM.Quantum.Osgood.Quadratic
