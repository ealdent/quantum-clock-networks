import NormalMatter
import NormalSparse

/-! # No common finite distribution order for the canonical scalar force and a symmetric ordinary normal -/
noncomputable section
namespace ADM.Quantum.NormalField
open TorusSpace Wheeler HJ Weight
open scoped InnerProductSpace
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048

variable {D E : Type*} [AddCommGroup D] [Module ℂ D]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {K : Op D} {M : L → Op D} {u : Interaction} {j : D →ₗ[ℂ] E}

theorem MatterDynamics.no_state (h : MatterDynamics K M u)
    (r : (setup K M).Realized j) (q : ∀ f, Sym j (M (fieldTest f)))
    {s : ℕ} (o : OrderBound j (fun n => M (fieldTest (mode n))) s)
    {x : D} (hx : ‖j x‖ = 1) : False := by
  obtain ⟨f,hf⟩ := no_smooth_momentum ((setup K M).squeeze_sym r)
    (fun n => q (mode n)) h.heat o hx
  refine hf ⟨((2:ℝ):ℂ) • momentum K M f,
    (((setup K M).clock_sym r).move (q f)).scale _ (Complex.conj_ofReal _),?_⟩
  intro n _
  rw [smul_move,h.canonical,smul_smul,Shear.coef,mul_comm (mode n),Complex.ofReal_mul]

theorem MatterDynamics.trivial (h : MatterDynamics K M u)
    (r : (setup K M).Realized j) (q : ∀ f, Sym j (M (fieldTest f)))
    {s : ℕ} (o : OrderBound j (fun n => M (fieldTest (mode n))) s) :
    j = 0 := by
  ext x
  change j x = 0
  by_contra ne
  apply h.no_state r q o (x := ((‖j x‖:ℂ)⁻¹) • x)
  rw [map_smul,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr ne)]

#print axioms MatterDynamics.no_state
#print axioms MatterDynamics.trivial
end ADM.Quantum.NormalField
