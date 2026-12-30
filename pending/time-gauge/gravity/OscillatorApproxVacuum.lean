import OscillatorApproxEnergy

/-! # Uniform residual closure over the whole lapse unit ball -/
noncomputable section
namespace ADM.Quantum.HalfFock.Oscillator.Approx
open TorusSpace Filter Axis Profile
open scoped InnerProductSpace ComplexConjugate Topology ContDiff
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 2200


/-- Fit a single value and control only a fixed countable family of
rapidly oscillating relative lapse directions at that very point. -/
def ModesAt (m c : ℝ) (σ : R) (v : Space) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ F, Section F ∧ ‖embed (F σ) - v‖ < ε ∧
    ∀ n, ‖residual m c F σ (σ * HJ.mode n)‖ < ε

/-- The unit ball here is pointwise bounded in relative lapse. At a
fixed positive smooth profile this is equivalent, up to fixed constants,
to bounding the absolute lapse. -/
def UniformAt (m c : ℝ) (σ : R) (v : Space) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ F, Section F ∧ ‖embed (F σ) - v‖ < ε ∧
    ∀ L, (∀ x, |eval x L| ≤ 1) → ‖residual m c F σ (σ*L)‖ < ε

variable {m c : ℝ} {σ : R} {v : Space}

theorem UniformAt.modes (u : UniformAt m c σ v) : ModesAt m c σ v := by
  intro ε he
  obtain ⟨F,h,a,b⟩ := u ε he
  refine ⟨F,h,a,fun n => b _ (fun x => ?_)⟩
  rw [HJ.mode_eval]
  exact Real.abs_sin_le_one _

theorem ModesAt.vacuum (u : ModesAt m c σ v) (hm : m ≠ 0) (hs : Profile.Positive σ) :
    ∃ z : ℂ, v = z • embed 1 := by
  let ε (n : ℕ) := 1 / ((n:ℝ)+1)
  have small : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose F h a b using fun n => u (ε n) (by unfold ε; positivity)
  have d : Tendsto (fun n => embed (F n σ)) atTop (𝓝 v) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => (a n).le) small
  have e := (((continuous_excess.tendsto v).comp d).norm.pow 2).const_mul (m^2)
  have r := (small.pow 2).const_mul 2
  have f := le_of_tendsto_of_tendsto' e r
    (fun n => excess_bound (h n) m c hs (fun k => (b n k).le))
  rw [zero_pow (by decide : 2 ≠ 0),mul_zero] at f
  apply (excess_zero v).mp
  by_contra ne
  exact (not_lt_of_ge f) (mul_pos (sq_pos_of_ne_zero hm) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr ne)))

theorem vacuum_uniform (m c : ℝ) (σ : R) (z : ℂ) :
    UniformAt m c σ (z • embed 1) := by
  intro ε he
  refine ⟨fun _ => z • (1:P),Section.constant _,?_,fun L _ => ?_⟩
  · rw [map_smul,sub_self,norm_zero]; exact he
  · simp only [residual,derivative,_root_.deriv_const',map_smul,generator_vacuum,
      smul_zero,map_zero,add_zero,norm_zero]
    exact he

theorem uniform_iff (hm : m ≠ 0) (hs : Profile.Positive σ) :
    UniformAt m c σ v ↔ ∃ z : ℂ, v = z • embed 1 := by
  refine ⟨fun u => u.modes.vacuum hm hs,?_⟩
  rintro ⟨z,rfl⟩
  exact vacuum_uniform _ _ _ _

theorem modes_iff (hm : m ≠ 0) (hs : Profile.Positive σ) :
    ModesAt m c σ v ↔ ∃ z : ℂ, v = z • embed 1 :=
  ⟨fun u => u.vacuum hm hs,fun e => ((uniform_iff hm hs).mpr e).modes⟩

theorem uniform_solution {Ψ : R → Space} (u : Solution m c Ψ)
    (hm : m ≠ 0) (hs : Profile.Positive σ) :
    UniformAt m c σ (Ψ σ) ↔ ∃ z : ℂ, ∀ τ, Profile.Positive τ → Ψ τ = z • embed 1 := by
  rw [uniform_iff hm hs]
  constructor
  · rintro ⟨z,e⟩
    exact ⟨z,fun τ ht => by rw [u.propagate hs ht,e,state_vacuum]⟩
  · exact fun ⟨z,e⟩ => ⟨z,e σ hs⟩

#print axioms ModesAt.vacuum
#print axioms vacuum_uniform
#print axioms uniform_iff
#print axioms modes_iff
#print axioms uniform_solution
end ADM.Quantum.HalfFock.Oscillator.Approx
