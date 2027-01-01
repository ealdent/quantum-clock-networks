import TorusShearPacketProjection

/-! # Normalization, exact support and approximation by the coherent source -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Packet.Shear
open Filter Set
open scoped Topology BigOperators ComplexConjugate InnerProductSpace
open LatticeCharge (Site)
open TorusQuantum (Mode Occ)
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1150000

/-- Extend the family to h ≤ 0 by its value at 1. -/
def parameter (h : ℝ) : ℝ := if 0 < h then h else 1

theorem parameter_pos (h : ℝ) : 0 < parameter h := by
  unfold parameter
  split <;> positivity

def packet (g : Fin 5) (z : ℂ) (h : ℝ) : ↥neutral :=
  (‖raw g z (parameter h)‖ : ℂ)⁻¹ • raw g z (parameter h)

theorem packet_unit (g : Fin 5) {z : ℂ} (hz : z ≠ 0) (h : ℝ) :
    ‖packet g z h‖ = 1 := by
  rw [packet, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _), inv_mul_cancel₀ (raw_pos g hz (parameter_pos h)).ne']

theorem packet_window {g : Fin 5} {z : ℂ} {h : ℝ} {μ : AllOcc}
    (hμ : (packet g z h).val μ ≠ 0) : μ ∈ window g z (parameter h) := by
  refine raw_support (fun he => hμ ?_)
  change (‖raw g z (parameter h)‖ : ℂ)⁻¹ • (raw g z (parameter h)).val μ = 0
  rw [he, smul_zero]

theorem packet_support (g : Fin 5) (z : ℂ) (h : ℝ) (μ : AllOcc)
    (hμ : (packet g z h).val μ ≠ 0) : ∃ n : ℕ, 0 < n ∧ μ = occ g n := by
  obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp (packet_window hμ)
  exact ⟨n, (keep_bounds (sq_nonneg _) hn).1, rfl⟩

theorem packet_orthogonal (g : Fin 5) (z : ℂ) (h : ℝ) :
    ⟪vacuum, packet g z h⟫_ℂ = 0 := by
  change ⟪basis AllMode 0, (packet g z h).val⟫_ℂ = 0
  rw [basis_left]
  by_contra he
  obtain ⟨n, hn, hn'⟩ := packet_support g z h 0 he
  exact hn.ne (by simpa only [occ, Multiset.card_replicate, Multiset.card_zero]
    using congrArg Multiset.card hn')

theorem packet_bound {g : Fin 5} {z : ℂ} {h : ℝ} (hh : 0 < h) {μ : AllOcc}
    (hμ : (packet g z h).val μ ≠ 0) : (μ.card : ℝ) * h ≤ Real.exp 1 * ‖z‖ ^ 2 + h := by
  have hw := packet_window hμ
  rw [parameter, if_pos hh] at hw
  obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hw
  have hu := (keep_bounds (show 0 ≤ mean z h from sq_nonneg _) hn).2
  rw [mean_eq z hh] at hu
  rw [occ, Multiset.card_replicate]
  refine (mul_le_mul_of_nonneg_right hu hh.le).trans_eq ?_
  field_simp

theorem packet_inner (S : Finset Site) (g : Fin 5) {z : ℂ} (hz : z ≠ 0)
    {h : ℝ} (hh : 0 < h) :
    ⟪(packet g z h).val, source (label g z ∘ embed S) h⟫_ℂ = (‖raw g z h‖ : ℂ) := by
  have hn : (‖raw g z h‖ : ℂ) ≠ 0 := by exact_mod_cast (raw_pos g hz hh).ne'
  rw [packet, parameter, if_pos hh, Submodule.coe_smul_of_tower, inner_smul_left,
    map_inv₀, Complex.conj_ofReal, raw_inner, sq, inv_mul_cancel_left₀ hn]

theorem packet_distance (S : Finset Site) (g : Fin 5) {z : ℂ} (hz : z ≠ 0)
    {h : ℝ} (hh : 0 < h) :
    ‖(packet g z h).val - source (label g z ∘ embed S) h‖ ^ 2 ≤
      4 * Real.exp (-mean z h) := by
  rw [norm_sub_sq (𝕜 := ℂ), packet_inner S g hz hh, RCLike.re_to_complex, Complex.ofReal_re,
    Submodule.norm_coe, packet_unit g hz, source_unit]
  have he := discarded (show 0 ≤ mean z h from sq_nonneg _)
  rw [← raw_sq g] at he
  linarith only [he, mul_le_of_le_one_right (norm_nonneg (raw g z h)) (raw_le g z h)]

theorem packet_close (S : Finset Site) (g : Fin 5) {z : ℂ} (hz : z ≠ 0) :
    Tendsto (fun h => ‖(packet g z h).val - source (label g z ∘ embed S) h‖)
      (𝓝[>] 0) (𝓝 0) := by
  have ht := (Real.tendsto_exp_neg_atTop_nhds_zero.comp (mean_tendsto hz)).const_mul 4
  rw [mul_zero] at ht
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (by simpa only [Real.sqrt_zero] using ht.sqrt)
  filter_upwards [self_mem_nhdsWithin] with h hh
  exact Real.le_sqrt_of_sq_le (packet_distance S g hz hh)

#print axioms packet_unit
#print axioms packet_orthogonal
#print axioms packet_bound
#print axioms packet_close
end ADM.Quantum.AntiWick.Infinite.Packet.Shear
