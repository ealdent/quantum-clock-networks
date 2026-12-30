import TorusBoundaryAntipodes

/-! # Arbitrarily small survival amplitude from opposite approximate phases -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.Boundary
open Filter Set
open AntiWick.Infinite.Ray (Approx)
open TorusTomography (Probe unit unit_norm)
open scoped InnerProductSpace ComplexConjugate
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1200000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem balance {U : E →L[ℂ] E} {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    {r : ℝ} (hr : 0 ≤ r) (he : ⟪x,y⟫_ℂ = ↑r)
    {ε : ℝ} (hp : ‖U x - x‖ < ε/2) (hm : ‖U y + y‖ < ε/2) :
    ∃ v : E, ‖v‖ = 1 ∧ ‖⟪v,U v⟫_ℂ‖ < ε := by
  obtain ⟨hn,ho⟩ := aligned hx hy hr he
  have h0 : x+y ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hn)
  have hh := unit_norm h0
  have h : ‖U (x+y) - (x-y)‖ < ε := by
    rw [map_add,show U x + U y - (x-y) = (U x - x) + (U y + y) by abel]
    exact (norm_add_le _ _).trans_lt (by linarith)
  let v := unit (x+y)
  have hz : ⟪v,x-y⟫_ℂ = 0 := by simp only [v,unit,inner_smul_left,ho,mul_zero]
  have hs : U v = (‖x+y‖ : ℂ)⁻¹ • U (x+y) := map_smul _ _ _
  refine ⟨v,hh,?_⟩
  rw [hs,inner_smul_right,← sub_zero ⟪v,U (x+y)⟫_ℂ,← hz,← inner_sub_right,norm_mul,
    norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_norm]
  have he' := norm_inner_le_norm (𝕜:=ℂ) v (U (x+y) - (x-y))
  rw [show ‖v‖ = 1 from hh,one_mul] at he'
  exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hn)).trans_lt (he'.trans_lt h)

theorem low_survival {U : E →L[ℂ] E}
    (h : ∀ z : ℂ, ‖z‖ = 1 → Approx U z) {ε : ℝ} (he : 0 < ε) :
    ∃ v : E, ‖v‖ = 1 ∧ ‖⟪v,U v⟫_ℂ‖ < ε := by
  obtain ⟨x,hx,hp⟩ := h 1 norm_one (ε/2) (half_pos he)
  obtain ⟨y,hy,hm⟩ := h (-1) (by simp) (ε/2) (half_pos he)
  obtain ⟨z,hz,ha⟩ := align ⟪x,y⟫_ℂ
  simp only [one_smul,neg_smul,sub_neg_eq_add] at hp hm
  have hn : ‖z • y‖ = 1 := by rw [norm_smul,hy,hz,mul_one]
  apply balance hx hn (norm_nonneg ⟪x,y⟫_ℂ) (by rw [inner_smul_right,ha]) hp
  rwa [map_smul,← smul_add,norm_smul,hz,one_mul]

#print axioms balance
#print axioms low_survival

end ADM.Quantum.TorusAtlas.Clip.Boundary
