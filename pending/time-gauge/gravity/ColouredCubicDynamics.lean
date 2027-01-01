import ColouredCubicForced
import ColouredCubicUniform
import ColouredCubicRate

/-! # Sharp existence criterion for the time-dependent free cubic test

For a constant source the convergent side gives a strongly continuous
trajectory from zero, uniformly approximated in time by its finite modes.
Failure of the criterion excludes even integrable solutions on open
time intervals with arbitrary initial data. -/
noncomputable section
namespace ADM.Quantum.HalfFock.ColouredCubic
open DensityCov.Momentum (Label cosine sine)
open TorusSpace Filter Axis WhiteCubic
open scoped Topology InnerProductSpace ComplexConjugate
open Classical
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 2400
set_option maxHeartbeats 1200000

open MeasureTheory

def response (m a b s : ℝ) (c : ℂ) (t : ℝ) (p : Pair) : ℂ :=
  (Complex.exp ((t:ℂ) * (-Complex.I * (energy m p:ℂ))) - 1) * profile m a (b+1) s c p

theorem response_bose (m a b s : ℝ) (c : ℂ) (t : ℝ) : Bose (response m a b s c t) := by
  constructor <;> intro p <;> simp only [response,(energy_bose m).1,(energy_bose m).2,
    (profile_bose m a (b+1) s c).1,(profile_bose m a (b+1) s c).2]

theorem response_bound (m a b s : ℝ) (c : ℂ) (t : ℝ) (p : Pair) :
    ‖response m a b s c t p‖^2 ≤ 4*‖profile m a (b+1) s c p‖^2 := by
  have h : ‖Complex.exp ((t:ℂ) * (-Complex.I * (energy m p:ℂ))) - 1‖ ≤ 2 := by
    apply (norm_sub_le _ _).trans
    rw [show (t:ℂ) * (-Complex.I * (energy m p:ℂ)) =
        ((-(t*energy m p):ℝ):ℂ)*Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I,norm_one]
    norm_num
  rw [response,norm_mul,mul_pow]
  exact mul_le_mul_of_nonneg_right
    ((pow_le_pow_left₀ (norm_nonneg _) h 2).trans (by norm_num)) (sq_nonneg _)

theorem response_deriv {m : ℝ} (hm : 0 < m) (a b s : ℝ) (c : ℂ) (p : Pair) (t : ℝ) :
    HasDerivAt (fun x : ℝ => Complex.I * (6 * response m a b s c x p))
      ((energy m p:ℂ) * (6 * response m a b s c t p) + 6 * profile m a b s c p) t := by
  have h := ((((((hasDerivAt_id' t).ofReal_comp.mul_const
    (-Complex.I*(energy m p:ℂ))).cexp.sub_const 1).mul_const
      (profile m a (b+1) s c p)).const_mul 6).const_mul Complex.I)
  apply h.congr_deriv
  rw [←profile_step hm a b s c p,response]
  push_cast
  ring_nf
  simp [Complex.I_sq]

theorem continuous_solution {m a b s : ℝ} (hm : 0 < m) (ha : 0 ≤ a) (hb : 0 ≤ b)
    {c : ℂ} (hc : c ≠ 0) (h : critical a (b+1) s) :
    ∃ ψ : ℝ → Space, Continuous ψ ∧ ψ 0 = 0 ∧
      (∀ t, Forced m a b s (fun _ => c) ψ t) ∧
      (∀ t, Represents (response m a b s c t) (ψ t)) ∧
      TendstoUniformly (fun n t => partialWave (response m a b s c t) n) ψ atTop := by
  have hs := ((profile_summable hm ha (show 0 ≤ b+1 by positivity) hc s).mpr h).mul_left 4
  have he (p : Pair) : Continuous (fun t => response m a b s c t p) := by
    unfold response
    fun_prop
  obtain ⟨ψ,hψ,hr,hl,hn⟩ := uniform_wave_limit (response_bose m a b s c) he hs
    (response_bound m a b s c)
  refine ⟨ψ,hψ,?_,fun t p => ?_,hr,hl⟩
  · have u := hn 0
    simp [response] at u
    exact u
  · simp only [hr _ p]
    exact response_deriv hm a b s c p t

theorem trajectory_iff {m a b s u v : ℝ} (hm : 0 < m) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (huv : u < v) {c : ℂ} (hc : c ≠ 0) :
    (∃ ψ : ℝ → Space, IntervalIntegrable ψ volume u v ∧
      ∀ t ∈ Set.Ioo u v, Forced m a b s (fun _ => c) ψ t) ↔ critical a (b+1) s := by
  constructor
  · rintro ⟨ψ,hψ,he⟩
    obtain ⟨t,ht⟩ := Set.nonempty_Ioo.mpr huv
    exact by_contra fun hn => hc (switching_zero hm ha hb hn continuousOn_const hψ he ht)
  · intro h
    obtain ⟨ψ,hψ,_,he,_⟩ := continuous_solution hm ha hb hc h
    exact ⟨ψ,hψ.intervalIntegrable _ _,fun t _ => he t⟩

theorem weakened_trajectory_iff {m ρ s u v : ℝ} (hm : 0 < m) (hρ : 0 ≤ ρ)
    (huv : u < v) {c : ℂ} (hc : c ≠ 0) :
    (∃ ψ : ℝ → Space, IntervalIntegrable ψ volume u v ∧
      ∀ t ∈ Set.Ioo u v, Forced m 1 ρ s (fun _ => c) ψ t) ↔
      1/2 < ρ ∨ ρ = 1/2 ∧ 1/2 < s := by
  rw [trajectory_iff hm (by norm_num) hρ huv hc,critical]
  exact or_congr (by constructor <;> intro <;> linarith)
    (and_congr (by constructor <;> intro <;> linarith) Iff.rfl)

#print axioms response_bound
#print axioms response_deriv
#print axioms continuous_solution
#print axioms trajectory_iff
#print axioms weakened_trajectory_iff
end ADM.Quantum.HalfFock.ColouredCubic
