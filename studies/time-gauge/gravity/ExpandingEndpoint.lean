import ExpandingBoundary

/-! # Nonvacuum weak solutions cannot settle at either endpoint -/
noncomputable section
namespace ADM.Quantum.Response
open TorusSpace Wheeler HJ Retarded
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1100000

open Filter
open scoped Topology InnerProductSpace
open HalfFock (P embed Space)
open HalfFock.Oscillator (generator)
open HalfFock.Oscillator.Profile (Positive Solution period rate_eval state_vacuum)

variable {σ : R} {m c d : ℝ} {Ψ : R → Space}

theorem Endpoint.ray (h : Endpoint Ψ σ d) (hd : d ≠ 0) (hm : m ≠ 0)
    (u : Solution m c Ψ) (hσ : Positive σ) {b : ℝ} (hb : 0 < b) : Ψ (b • σ) = Ψ σ := by
  obtain ⟨j,hj⟩ := positive_step u.speed hm hd
  let T := (j:ℝ)*(2*Real.pi)*c/m/d
  apply HalfFock.test_ext
  intro p
  obtain ⟨z,hz⟩ := h p
  have k (a : ℝ) (ha : 0 < a) : ⟪embed p,Ψ (a • σ)⟫_ℂ = z := by
    let v : ℕ → ℝ := fun n => (n:ℝ)*T + Real.log a/d
    have hv : Tendsto v atTop atTop :=
      tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const hj)
    have lim : Tendsto (fun _ : ℕ => ⟪embed p,Ψ (a • σ)⟫_ℂ) atTop (𝓝 z) := by
      apply (hz.comp hv).congr'
      filter_upwards with n
      dsimp only [Function.comp_def]
      have he := positive_multiple hσ (Real.exp_pos (d * v n))
      have w := positive_multiple hσ ha
      rw [u.propagate w he]
      congr 1
      apply (period hm u.speed w he).mpr
      refine ⟨n*j,?_⟩
      rw [smul_smul,← Real.exp_log ha,← Real.exp_add]
      congr 2
      unfold v T
      push_cast
      field_simp
    exact tendsto_nhds_unique tendsto_const_nhds lim
  rw [k _ hb,← k 1 zero_lt_one,one_smul]

theorem Endpoint.rigid (h : Endpoint Ψ σ d) (hd : d ≠ 0) (hm : m ≠ 0)
    (u : Solution m c Ψ) (hσ : Positive σ) :
    ∃ z : ℂ, ∀ τ, Positive τ → Ψ τ = z • embed 1 := by
  have e : Ψ σ = ⟪embed 1,Ψ σ⟫_ℂ • embed 1 := by
    apply weak_ground hm
    intro p
    have b : (fun t : ℝ => ⟪embed p,Ψ (σ + t • σ)⟫_ℂ) =ᶠ[𝓝 0]
        (fun _ => ⟪embed p,Ψ σ⟫_ℂ) := by
      filter_upwards [lt_mem_nhds (show (-1:ℝ) < 0 by norm_num)] with t ht
      rw [show σ + t • σ = (1+t) • σ by rw [add_smul,one_smul],
        h.ray hd hm u hσ (show 0 < 1+t by linarith)]
    have k := (u.weak σ hσ σ p).unique
      ((hasDerivAt_const (0:ℝ) _).congr_of_eventuallyEq b)
    have r : HalfFock.Oscillator.Profile.rate σ σ = 1 := by
      apply eval_ext
      intro x
      rw [rate_eval σ hσ,map_one,div_self (hσ x).ne']
    rw [r] at k
    exact (mul_eq_zero.mp k).resolve_left
      (div_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr u.speed))
  refine ⟨⟪embed 1,Ψ σ⟫_ℂ,fun τ hτ => ?_⟩
  nth_rw 1 [u.propagate hσ hτ]
  nth_rw 1 [e]
  rw [state_vacuum]

#print axioms Endpoint.ray
#print axioms Endpoint.rigid

end ADM.Quantum.Response
