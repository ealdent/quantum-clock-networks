import GowdyHistoryWeak
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Dense strong orbits exclude deficiency vectors

An orthogonal vector to an imaginary translate of the graph gives a
weak solution with exponential growth in one time direction. Its overlap
with each strong orbit is constant, hence vanishes by testing in the
opposite time direction.
-/
noncomputable section
namespace ADM.Gowdy.History
open Filter
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 650000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The dense collection of initial data need only have individual
solutions. There is no group assumption on the choice of orbits. -/
theorem autonomous_deficiency (H : LinearPMap ℂ E E)
    (hd : Dense {x : E | ∃ u : ℝ → E, u 0 = x ∧ (∀ t, ‖u t‖ = ‖x‖) ∧
      ∀ t, ∃ hx : u t ∈ H.domain, HasDerivAt u ((-Complex.I) • H ⟨u t,hx⟩) t})
    {σ : ℝ} (hσ : σ ≠ 0) {v : E}
    (hv : ∀ z : H.domain, ⟪H z + ((σ : ℂ) * Complex.I) • z.val,v⟫_ℂ = 0) : v = 0 := by
  let y (t : ℝ) := (Real.exp (σ*t) : ℂ) • v
  have hw : Dynamics.Weak (fun _ => H) y := by
    refine ⟨by unfold y; fun_prop,?_⟩
    intro t z
    have he : ⟪H z,v⟫_ℂ = (σ:ℂ) * Complex.I * ⟪z.val,v⟫_ℂ := by
      have h := hv z
      rw [inner_add_left,inner_smul_left,map_mul,Complex.conj_ofReal,
        Complex.conj_I,mul_neg,neg_mul,← sub_eq_add_neg,sub_eq_zero] at h
      exact h
    simp only [y,inner_smul_right,he]
    refine ((((hasDerivAt_id' t).const_mul σ).exp.ofReal_comp).mul_const
      ⟪z.val,v⟫_ℂ).congr_deriv ?_
    rw [mul_one,Complex.ofReal_mul]
    ring_nf
    simp [Complex.I_sq]
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  refine hd.induction (P := fun x => ⟪x,v⟫_ℂ = 0) ?_
    (isClosed_eq (by fun_prop) continuous_const) v
  rintro x ⟨u,h₀,hn,hu⟩
  have hb (s : ℝ) : ‖⟪x,v⟫_ℂ‖ ≤ ‖x‖ * (Real.exp s * ‖v‖) := by
    have he := hw.constant hu (s / σ) 0
    rw [h₀,show y 0 = v by simp [y]] at he
    rw [he]
    refine (norm_inner_le_norm _ _).trans_eq ?_
    unfold y
    rw [hn,norm_smul,Complex.norm_real,Real.norm_eq_abs,
      mul_div_cancel₀ _ hσ,abs_of_pos (Real.exp_pos _)]
  have ht := (Real.tendsto_exp_atBot.mul_const ‖v‖).const_mul ‖x‖
  rw [zero_mul,mul_zero] at ht
  exact norm_le_zero_iff.mp (ge_of_tendsto ht (Eventually.of_forall hb))

#print axioms autonomous_deficiency

end ADM.Gowdy.History
