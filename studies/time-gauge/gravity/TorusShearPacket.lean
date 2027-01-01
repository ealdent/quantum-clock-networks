import TorusShearPacketState
import TorusShearPacketLocalization

/-! # Nonvacuum packets at arbitrary nonzero complex shear labels -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Packet
open Filter
open scoped Topology InnerProductSpace
open LatticeCharge (Site)
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1150000

theorem Shear.packet_localized (g : Fin 5) {z : ℂ} (hz : z ≠ 0) :
    Localized (Pi.single (Sum.inl g : AllMode) z) (Shear.packet g z) :=
  Shear.localized_of_close (fun h _ => Shear.packet_unit g hz h)
    (fun S => Shear.packet_close S g hz)

/-- A single family in the exact neutral Hilbert space. Positive shear
occupations alone occur, and h times the particle count stays bounded. -/
theorem exists_shear_packet (g : Fin 5) (z : ℂ) (hz : z ≠ 0) :
    ∃ ψ : ℝ → ↥neutral, Localized (Pi.single (Sum.inl g : AllMode) z) ψ ∧
      (∀ h μ, (ψ h).val μ ≠ 0 → ∃ n : ℕ, 0 < n ∧ μ = Multiset.replicate n (Sum.inl g : AllMode)) ∧
      (∀ h, ⟪vacuum, ψ h⟫_ℂ = 0) ∧
      ∃ K : ℝ, 0 < K ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ μ, (ψ h).val μ ≠ 0 → (μ.card : ℝ) * h ≤ K := by
  refine ⟨Shear.packet g z, Shear.packet_localized g hz, Shear.packet_support g z,
    Shear.packet_orthogonal g z, Real.exp 1 * ‖z‖ ^ 2 + 1, by positivity, ?_⟩
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with h hh μ hμ
  exact (Shear.packet_bound hh.1 hμ).trans (add_le_add_left hh.2 _)

theorem Shear.vacuum_source (S : Finset Site) (h : ℝ) :
    vacuum.val = source ((0 : Labels) ∘ embed S) h := by
  have hz : Shear.label 0 0 = 0 := by simp [Shear.label]
  have hv : ⟪vacuum.val, source ((0 : Labels) ∘ embed S) h⟫_ℂ = 1 := by
    change ⟪basis AllMode 0, source ((0 : Labels) ∘ embed S) h⟫_ℂ = 1
    rw [basis_left]
    simpa [hz, Shear.occ, Shear.mean, Shear.amplitude] using Shear.source_entry S 0 0 h 0
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [norm_sub_sq (𝕜 := ℂ), hv, Submodule.norm_coe, vacuum_unit, source_unit]
  norm_num

theorem vacuum_localized : Localized 0 (fun _ => vacuum) := by
  refine Shear.localized_of_close (fun _ _ => vacuum_unit) fun S => ?_
  simp only [← Shear.vacuum_source, sub_self, norm_zero]
  exact tendsto_const_nhds

#print axioms exists_shear_packet
#print axioms vacuum_localized
end ADM.Quantum.AntiWick.Infinite.Packet
