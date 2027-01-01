import GowdyVolumeUVZenoBase

/-! # Vacuum projections do not increase any Fourier position mass -/

noncomputable section
namespace ADM.Gowdy.VolumeUVZeno
open History MeasureTheory Filter ArealWindow VolumeFlow
open ArealFourier (fourier tensor tensor_ae)
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 850000
set_option maxRecDepth 3000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 3200

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {U : ℝ → ℝ → Product.Op (Kin E)} {Ω : E}
variable {d : ℝ → ℝ} {H : ℕ → ℝ} {L : ℝ → ℝ → ℂ} {K C : ℝ}
variable {m n : ℕ} {f : Weyl.H}

theorem project_inner (hΩ : ‖Ω‖ = 1) (z : ℂ) :
    ⟪Ω,z • Ω⟫_ℂ = z := by
  rw [inner_smul_right, inner_self_eq_norm_sq_to_K, hΩ]
  simp

theorem P_idem (hΩ : ‖Ω‖ = 1) (x : Kin E) : P Ω (P Ω x) = P Ω x := by
  apply Lp.ext
  filter_upwards [P_ae Ω (P Ω x), P_ae Ω x] with k h₁ h₂
  rw [h₁, h₂, project_inner hΩ]

theorem P_le (hΩ : ‖Ω‖ = 1) (x : Kin E) : ‖P Ω x‖ ≤ ‖x‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [P_ae Ω x] with k hk
  rw [hk, norm_smul, hΩ, mul_one]
  simpa only [hΩ, one_mul] using norm_inner_le_norm (𝕜 := ℂ) Ω (x k)

variable [CompleteSpace E]

theorem P_event (hΩ : ‖Ω‖ = 1) {S : Set ℝ} (hS : MeasurableSet S) (x : Kin E) :
    ‖event hS (fourier (P Ω x))‖ ≤ ‖event hS (fourier x)‖ := by
  rw [P, ← lift_fourier, ← lift_event]
  exact P_le hΩ _

theorem compressed_left (hΩ : ‖Ω‖ = 1) (hU : Causal U)
    (hm : 0 < m) (hn : n ≤ m) (c : ℝ) (x : Kin E) :
    ‖left c (fourier (compressed U Ω m n x))‖ ≤ ‖left c (fourier x)‖ := by
  induction n with
  | zero => rw [compressed]
  | succ n ih =>
    obtain ⟨ha, hab, hb, _⟩ := partition hm hn
    rw [compressed]
    exact (P_event hΩ measurableSet_Iic _).trans
      ((hU ha hab hb c _).trans (ih (n.le_succ.trans hn)))

#print axioms project_inner
#print axioms P_idem
#print axioms P_le
#print axioms P_event
#print axioms compressed_left

end ADM.Gowdy.VolumeUVZeno
