import TorusShortPhase
import TorusOccupation

/-! # Vanishing contrast for subcritical mode occupations -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.Short
open Filter Set
open LatticeCharge (Site idx)
open TorusUnitary (Path)
open AntiWick.Infinite (AllMode AllOcc neutral physical component vacuum vacuum_unit)
open AntiWick (Invariant)
open AntiWick.Infinite.Packet (Localized scaled observable)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {s c a : ℝ} {u : Atlas s c}

open AntiWick.Infinite.Occupation
variable {A : Family} {α : Labels} {L : ℝ} {ψ : ℝ → ↥neutral}

def Invisible (A : Family) (κ s : ℝ) (ψ : ℝ → ↥neutral) :=
  ∀ D ≥ 0, ∀ ε > 0, ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ v ∈ Icc 0 D,
    ∀ B : ↥neutral →L[ℂ] ↥neutral, ‖B‖ ≤ 1 →
      let x := propagator A κ s h v (ψ h)
      ‖⟪x,B x⟫_ℂ - ⟪ψ h,B (ψ h)⟫_ℂ‖ ≤ ε

theorem expectation_bound {x y : ↥neutral} {B : ↥neutral →L[ℂ] ↥neutral}
    (hb : ‖B‖ ≤ 1) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖⟪x,B x⟫_ℂ - ⟪y,B y⟫_ℂ‖ ≤ 2 * ‖x-y‖ := by
  have hh (z : ↥neutral) : ‖B z‖ ≤ ‖z‖ :=
    (B.le_opNorm z).trans (mul_le_of_le_one_left (norm_nonneg _) hb)
  have he : ⟪x,B x⟫_ℂ - ⟪y,B y⟫_ℂ = ⟪x-y,B x⟫_ℂ + ⟪y,B (x-y)⟫_ℂ := by
    rw [inner_sub_left,map_sub,inner_sub_right]; abel
  rw [he,two_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (norm_inner_le_norm _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) ((hh _).trans_eq hx))
  · exact (norm_inner_le_norm _ _).trans (by rw [hy,one_mul]; exact hh _)

theorem invisible (ha : Stable A s) (hc : Center A s α L) (hψ : Localized α ψ)
    (κ : ℝ) : Invisible A κ s ψ := by
  intro D hD ε he
  filter_upwards [self_mem_nhdsWithin, local_phase ha hc hψ κ D hD _ (half_pos he)]
    with h hh hp v hv B hb
  have hu := hψ.unit h hh
  have h1 : ‖propagator A κ s h v (ψ h)‖ = 1 := by rw [propagator,Path.U_norm,hu]
  have h2 : ‖phasor κ L v • ψ h‖ = 1 := by rw [norm_smul,phasor_norm,hu,mul_one]
  have h3 := expectation_bound hb h1 h2
  have h4 : conj (phasor κ L v) * phasor κ L v = 1 := by
    rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,phasor_norm]; norm_num
  rw [map_smul,inner_smul_left,inner_smul_right,← mul_assoc,h4,one_mul] at h3
  exact h3.trans ((mul_le_mul_of_nonneg_left (hp v hv) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
    (mul_div_cancel₀ _ (by norm_num)))

theorem low_modes (ha : Stable A s) (hc : Center A s 0 L)
    {N : AllMode → ℝ → ℝ} (hu : ∀ h > 0, ‖ψ h‖ = 1)
    (hm : ∀ i, ∀ᶠ h in 𝓝[>] 0, ModeBound (ψ h).val i (N i h))
    (hl : ∀ i, Tendsto (fun h => h * N i h) (𝓝[>] 0) (𝓝 0)) (κ : ℝ) :
    Invisible A κ s ψ := invisible ha hc (localized_of_eventually_mode_bound hu hm hl) κ

theorem low_cap (ha : Stable A s) (hc : Center A s 0 L)
    {K : ℝ → ℕ} (hu : ∀ h > 0, ‖ψ h‖ = 1)
    (hm : ∀ h > 0, ParticleCap (ψ h).val (K h))
    (hl : Tendsto (fun h => h * (K h : ℝ)) (𝓝[>] 0) (𝓝 0)) (κ : ℝ) :
    Invisible A κ s ψ := invisible ha hc (localized_of_particle_cap hu hm hl) κ

#print axioms expectation_bound
#print axioms invisible
#print axioms low_modes
#print axioms low_cap

end ADM.Quantum.TorusAtlas.Clip.Short
