import TorusRayEvolution

/-! # Approximate eigenphases of a time-ordered propagator -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Ray
open Filter MeasureTheory Set
open scoped Topology Real ContDiff BigOperators ComplexConjugate InnerProductSpace ENNReal
set_option synthInstance.maxHeartbeats 245000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1100000

open TorusUnitary (Path)
attribute [local instance] TorusUnitary.Path.realE
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Membership of the approximate point spectrum, using the actual norm on E. -/
def Approx (U : E →L[ℂ] E) (z : ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ x : E, ‖x‖ = 1 ∧ ‖U x - z • x‖ < ε

theorem phase_approx [CompleteSpace E] (A : TorusUnitary.Path E) (κ : ℝ)
    {r t : ℝ} (hr : r ≤ t) (h : ℝ → ℝ) (hc : ContinuousOn h (Icc r t))
    (ha : ∀ ε : ℝ, 0 < ε → ∃ x : E, ‖x‖ = 1 ∧ ∀ v ∈ Icc r t,
      ‖A.H v x - (h v : ℂ) • x‖ ≤ ε) :
    Approx (A.U κ r t) (Complex.exp (-Complex.I * (κ : ℂ) *
      Complex.ofReal (∫ y in r..t, h y))) := by
  intro ε hε
  let K : ℝ := |κ| * ‖t-r‖
  have hk : 0 ≤ K := by unfold K; positivity
  let δ := ε / (K+1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨x,hx,hδx⟩ := ha δ hδ
  refine ⟨x,hx,?_⟩
  have e := approximate_phase A κ hr h hc x hδx
  rw [intervalIntegral.integral_ofReal,norm_sub_rev] at e
  apply e.trans_lt
  calc
    |κ| * δ * ‖t-r‖ = δ * K := by unfold K; ring
    _ < δ * (K+1) := mul_lt_mul_of_pos_left (lt_add_one _) hδ
    _ = ε := div_mul_cancel₀ _ (by positivity : K+1 ≠ 0)

/-- Every interval at least a full turn wide contains a representative of any angle. -/
private theorem turn {a b : ℝ} (h : 2 * Real.pi ≤ |b-a|) (y : ℝ) :
    ∃ n : ℤ, y + n * (2 * Real.pi) ∈ uIcc a b := by
  let n := ⌈(min a b - y) / (2 * Real.pi)⌉
  refine ⟨n,?_⟩
  have hl : min a b - y ≤ n * (2 * Real.pi) :=
    (div_le_iff₀ Real.two_pi_pos).mp (Int.le_ceil _)
  have hu : (n : ℝ) - 1 < (min a b - y) / (2 * Real.pi) :=
    sub_lt_iff_lt_add.mpr (Int.ceil_lt_add_one _)
  have hu' := (lt_div_iff₀ Real.two_pi_pos).mp hu
  have hw : 2 * Real.pi ≤ max a b - min a b := by
    rcases le_total a b with h'|h'
    · rwa [max_eq_right h',min_eq_left h',← abs_of_nonneg (sub_nonneg.mpr h')]
    · rw [max_eq_left h',min_eq_right h',← neg_sub b a,← abs_of_nonpos (sub_nonpos.mpr h')]
      exact h
  change min a b ≤ _ ∧ _ ≤ max a b
  constructor <;> linarith

theorem circle {U : E →L[ℂ] E} {κ : ℝ} (f : ℝ → ℝ) (hf : Continuous f)
    (ha : ∀ θ, Approx U (Complex.exp (-Complex.I * (κ : ℂ) * (f θ : ℂ))))
    (h : 2 * Real.pi ≤ |κ| * |f Real.pi - f 0|) :
    ∀ z : ℂ, ‖z‖ = 1 → Approx U z := by
  intro z hz
  let g : ℝ → ℝ := fun θ => -κ * f θ
  have hg : Continuous g := continuous_const.mul hf
  have hw : 2 * Real.pi ≤ |g Real.pi - g 0| := by
    rwa [show g Real.pi - g 0 = -κ * (f Real.pi - f 0) by unfold g; ring,abs_mul,abs_neg]
  obtain ⟨n,hn⟩ := turn hw z.arg
  obtain ⟨θ,_,hθ⟩ := intermediate_value_uIcc hg.continuousOn hn
  have he : Complex.exp (-Complex.I * (κ : ℂ) * (f θ : ℂ)) =
      Complex.exp ((z.arg : ℂ) * Complex.I) := by
    refine Complex.exp_eq_exp_iff_exists_int.mpr ⟨n,?_⟩
    change -κ * f θ = _ at hθ
    have heq := congrArg Complex.ofReal hθ
    push_cast at heq
    linear_combination Complex.I * heq
  have harg := Complex.norm_mul_exp_arg_mul_I z
  rw [hz,Complex.ofReal_one,one_mul] at harg
  exact (he.trans harg) ▸ ha θ

#print axioms phase_approx
#print axioms circle

end ADM.Quantum.AntiWick.Infinite.Ray
